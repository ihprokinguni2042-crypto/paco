use std::collections::HashMap;

use cranelift_module::FuncId;
use cranelift_object::ObjectProduct;
use cranelift_object::object::write::{
    Relocation, SectionId, StandardSection, StandardSegment, SymbolId, SymbolSection,
};
use cranelift_object::object::{
    self, BinaryFormat, Endianness, Object, ObjectSymbol, RelocationEncoding, RelocationFlags, RelocationKind,
    SectionKind, SymbolFlags, SymbolKind, SymbolScope,
};
use gimli::write::{Address, AttributeValue, DwarfUnit, EndianVec, LineProgram, LineString, Sections, Writer};
use gimli::{Encoding, Format, LineEncoding, RunTimeEndian};

/// One function's code size, and the file, line and column of the code from
/// each offset on, in address order.
pub(crate) struct FunctionLines<'a> {
    pub(crate) size: u32,
    pub(crate) rows: Vec<(u32, (&'a str, u32, u32))>,
}

pub(crate) const PRODUCER: &[u8] = b"paco";

#[derive(Clone)]
enum Target {
    Symbol(usize),
    Section(gimli::SectionId),
}

#[derive(Clone)]
struct Reloc {
    offset: u64,
    size: u8,
    target: Target,
    addend: i64,
}

#[derive(Clone)]
struct RelocWriter {
    data: EndianVec<RunTimeEndian>,
    relocs: Vec<Reloc>,
}

impl Writer for RelocWriter {
    type Endian = RunTimeEndian;

    fn endian(&self) -> RunTimeEndian {
        self.data.endian()
    }

    fn len(&self) -> usize {
        self.data.len()
    }

    fn write(&mut self, bytes: &[u8]) -> gimli::write::Result<()> {
        self.data.write(bytes)
    }

    fn write_at(&mut self, offset: usize, bytes: &[u8]) -> gimli::write::Result<()> {
        self.data.write_at(offset, bytes)
    }

    fn write_address(&mut self, address: Address, size: u8) -> gimli::write::Result<()> {
        match address {
            Address::Constant(value) => self.write_udata(value, size),
            Address::Symbol { symbol, addend } => {
                self.relocs.push(Reloc { offset: self.len() as u64, size, target: Target::Symbol(symbol), addend });
                self.write_udata(0, size)
            }
        }
    }

    fn write_offset(&mut self, value: usize, section: gimli::SectionId, size: u8) -> gimli::write::Result<()> {
        let offset = self.len();
        self.relocs.push(Reloc { offset: offset as u64, size, target: Target::Section(section), addend: value as i64 });
        self.write_udata(0, size)
    }

    fn write_offset_at(
        &mut self,
        offset: usize,
        value: usize,
        section: gimli::SectionId,
        size: u8,
    ) -> gimli::write::Result<()> {
        self.relocs.push(Reloc { offset: offset as u64, size, target: Target::Section(section), addend: value as i64 });
        self.write_udata_at(offset, 0, size)
    }
}

/// The `.debug_info` and `.debug_line` sections of `functions`, each with its
/// address, written with `writer`.
fn sections<W: Writer + Clone>(functions: &[(Address, &FunctionLines<'_>)], writer: W) -> Result<Sections<W>, String> {
    let encoding = Encoding { format: Format::Dwarf32, version: 4, address_size: 8 };
    let mut dwarf = DwarfUnit::new(encoding);
    dwarf.unit.line_program = line_program(encoding, functions);
    let root = dwarf.unit.root();
    let entry = dwarf.unit.get_mut(root);
    entry.set(gimli::DW_AT_producer, AttributeValue::String(PRODUCER.to_vec()));
    entry.set(gimli::DW_AT_language, AttributeValue::Language(gimli::DW_LANG_C));
    let name = functions.iter().find_map(|(_, function)| function.rows.first()).map_or("paco", |(_, (file, ..))| file);
    entry.set(gimli::DW_AT_name, AttributeValue::String(name.as_bytes().to_vec()));
    entry.set(gimli::DW_AT_comp_dir, AttributeValue::String(b".".to_vec()));
    for (address, function) in functions {
        let id = dwarf.unit.add(root, gimli::DW_TAG_subprogram);
        let subprogram = dwarf.unit.get_mut(id);
        subprogram.set(gimli::DW_AT_low_pc, AttributeValue::Address(*address));
        subprogram.set(gimli::DW_AT_high_pc, AttributeValue::Udata(u64::from(function.size)));
    }

    let mut sections = Sections::new(writer);
    dwarf.write(&mut sections).map_err(|error| format!("failed to write debug info: {error}"))?;
    Ok(sections)
}

/// Adds the debug sections of `functions`, which `product` declares, to
/// `product`. The linker gives them the addresses.
pub(crate) fn emit(product: &mut ObjectProduct, functions: &[(FuncId, FunctionLines<'_>)]) -> Result<(), String> {
    if functions.is_empty() {
        return Ok(());
    }
    let symbols: Vec<SymbolId> = functions.iter().map(|(id, _)| product.function_symbol(*id)).collect();
    let address = |symbol| Address::Symbol { symbol, addend: 0 };
    let functions: Vec<_> =
        functions.iter().enumerate().map(|(index, (_, function))| (address(index), function)).collect();
    let writer = RelocWriter { data: EndianVec::new(RunTimeEndian::Little), relocs: Vec::new() };
    let mut sections = sections(&functions, writer)?;

    let format = product.object.format();
    let segment = product.object.segment_name(StandardSegment::Debug).to_vec();
    let mut section_ids: Vec<(gimli::SectionId, SectionId, Vec<Reloc>)> = Vec::new();
    let mut failure = None;
    sections
        .for_each_mut(|id, writer| {
            let taken = std::mem::take(&mut writer.relocs);
            if writer.data.len() == 0 {
                return Ok::<(), ()>(());
            }
            let section =
                product.object.add_section(segment.clone(), id.name().as_bytes().to_vec(), SectionKind::Debug);
            product.object.append_section_data(section, writer.data.slice(), 1);
            section_ids.push((id, section, taken));
            Ok(())
        })
        .ok();
    for (_, section, relocs) in &section_ids {
        for reloc in relocs {
            let symbol = match reloc.target {
                Target::Symbol(index) => symbols[index],
                Target::Section(target) => {
                    let Some((_, target, _)) = section_ids.iter().find(|(id, ..)| *id == target) else {
                        failure = Some(format!("debug section {} is missing", target.name()));
                        continue;
                    };
                    product.object.section_symbol(*target)
                }
            };
            let kind = match reloc.target {
                Target::Section(_) if format == BinaryFormat::Coff => RelocationKind::SectionOffset,
                _ => RelocationKind::Absolute,
            };
            let flags = RelocationFlags::Generic { kind, encoding: RelocationEncoding::Generic, size: reloc.size * 8 };
            product
                .object
                .add_relocation(*section, Relocation { offset: reloc.offset, symbol, addend: reloc.addend, flags })
                .map_err(|error| format!("failed to relocate debug info: {error}"))?;
        }
    }
    failure.map_or(Ok(()), Err)
}

/// The line table: one sequence per function, one row per `(offset, location)`.
fn line_program(encoding: Encoding, functions: &[(Address, &FunctionLines<'_>)]) -> LineProgram {
    let mut program = LineProgram::new(
        encoding,
        LineEncoding::default(),
        LineString::String(b".".to_vec()),
        None,
        LineString::String(PRODUCER.to_vec()),
        None,
    );
    let directory = program.default_directory();
    // Most rows are in the file of the one before.
    let mut last = None;
    for (address, function) in functions {
        program.begin_sequence(Some(*address));
        for &(offset, (name, line, column)) in &function.rows {
            let file = match last {
                Some((last, id)) if last == name => id,
                _ => program.add_file(LineString::String(name.as_bytes().to_vec()), directory, None),
            };
            last = Some((name, file));
            let row = program.row();
            row.address_offset = u64::from(offset);
            row.file = file;
            row.line = u64::from(line);
            row.column = u64::from(column);
            program.generate_row();
        }
        program.end_sequence(u64::from(function.size));
    }
    program
}

/// The lines of a Mach-O program. Its linker leaves debug information in the
/// objects, so this writes the file that panic traces read, after the link and
/// from the addresses the binary has.
pub struct Lines<'a> {
    /// Each function by its symbol.
    pub(crate) functions: Vec<(String, FunctionLines<'a>)>,
}

impl Lines<'_> {
    /// An object with the functions that `binary` has, at their addresses there,
    /// and the lines of the ones of the program.
    pub fn write(&self, binary: &[u8]) -> Result<Vec<u8>, String> {
        let failed = |error: object::Error| format!("failed to read the linked binary: {error}");
        let binary = object::File::parse(binary).map_err(failed)?;
        let mut object = object::write::Object::new(BinaryFormat::MachO, binary.architecture(), Endianness::Little);
        // The first section is at 0, and is empty, so a symbol in it has the
        // address it is given.
        let text = object.section_id(StandardSection::Text);
        let mut addresses = HashMap::new();
        for symbol in binary.symbols().filter(|symbol| symbol.is_definition() && symbol.kind() == SymbolKind::Text) {
            let name = symbol.name().map_err(failed)?;
            let name = name.strip_prefix('_').unwrap_or(name);
            addresses.insert(name, symbol.address());
            object.add_symbol(object::write::Symbol {
                name: name.as_bytes().to_vec(),
                value: symbol.address(),
                size: 0,
                kind: SymbolKind::Text,
                scope: SymbolScope::Linkage,
                weak: false,
                section: SymbolSection::Section(text),
                flags: SymbolFlags::None,
            });
        }
        let place = |(name, function)| Some((Address::Constant(*addresses.get(name)?), function));
        let functions: Vec<_> =
            self.functions.iter().filter_map(|(name, function)| place((name.as_str(), function))).collect();
        let segment = object.segment_name(StandardSegment::Debug).to_vec();
        let sections = sections(&functions, EndianVec::new(RunTimeEndian::Little))?;
        let added = sections.for_each(|id, data| {
            if data.len() > 0 {
                let name = id.name().replacen('.', "__", 1).into_bytes();
                let section = object.add_section(segment.clone(), name, SectionKind::Debug);
                object.append_section_data(section, data.slice(), 1);
            }
            Ok::<(), std::convert::Infallible>(())
        });
        let Ok(()) = added;
        object.write().map_err(|error| format!("failed to write debug info: {error}"))
    }
}
