//! Per-type drop and clone glue: one `(ptr) -> void` function per owning
//! type. Drop releases what the value at `ptr` owns; clone fixes up a fresh
//! bitwise copy at `ptr` so it owns its own heap storage.

use std::collections::HashMap;

use inkwell::IntPredicate;
use inkwell::module::Linkage;
use inkwell::values::{FunctionValue, IntValue, PointerValue};

use paco_mir::generator::RESUME_OFFSET;
use paco_mir::glue::{
    CELL_LOCK_OFFSET, CELL_VALUE_OFFSET, CLOSURE_DROP_FN, CLOSURE_HEADER, CellGuard, CellRelease, OBJECT_VTABLE_OFFSET,
    STATIC_ENV_COUNT, boxed, crosses_tasks, dyn_owner, element_size, glue_fields, handle_fns, is_cell, is_generator,
    owning_types, user_drop_fns,
};
use paco_mir::{ALLOCATOR_ALIGN, Body};
use paco_types::Type;

use crate::codegen::Generator;

pub(crate) fn build(generator: &mut Generator<'_, '_, '_>, bodies: &[(String, Body)], imports: &[(String, Body)]) {
    let all_bodies: Vec<(String, Body)> = bodies.iter().chain(imports).cloned().collect();
    let user_drops = user_drop_fns(all_bodies.iter().map(|(name, body)| (name.as_str(), body)), generator.layouts);
    let owning = owning_types(bodies.iter().map(|(_, body)| body), generator.layouts, &user_drops);
    let glue_type = generator.context.void_type().fn_type(&[generator.ptr().into()], false);
    for (index, ty) in owning.iter().enumerate() {
        let drop = generator.module.add_function(&format!("__paco_drop_{index}"), glue_type, Some(Linkage::Internal));
        let clone = generator.module.add_function(&format!("__paco_clone_{index}"), glue_type, Some(Linkage::Internal));
        generator.glue.insert(ty.clone(), (drop, clone));
    }
    let user_drops: HashMap<Type, FunctionValue<'_>> = user_drops
        .into_iter()
        .map(|(ty, name)| (ty, generator.module.get_function(&name).expect("user drop is declared")))
        .collect();
    for ty in &owning {
        let (drop, clone) = generator.glue[ty];
        for (function, is_drop) in [(drop, true), (clone, false)] {
            let entry = generator.block(function);
            generator.builder.position_at_end(entry);
            let address = function.get_first_param().expect("glue parameter").into_pointer_value();
            let entered = is_drop.then(|| {
                let flag = generator.entry_alloca(entry, 1, 1);
                generator.store(flag, 0, generator.i8().const_zero().into());
                flag
            });
            let emitter = Emitter { generator, function, entry, entered };
            if is_drop {
                if let Some(user) = user_drops.get(&generator.layouts.canonical(ty)) {
                    match generator.layouts.live_offset(ty) {
                        Some(offset) => {
                            let live = generator.load(generator.i8().into(), address, offset as i64).into_int_value();
                            let call = generator.block(function);
                            let contents = generator.block(function);
                            generator.branch_if(live, call, contents);
                            generator.builder.position_at_end(call);
                            generator.call(*user, &[address.into()]);
                            emitter.after_call();
                            generator.builder.build_unconditional_branch(contents).expect("br");
                            generator.builder.position_at_end(contents);
                        }
                        None => {
                            generator.call(*user, &[address.into()]);
                            emitter.after_call();
                        }
                    }
                }
                emitter.drop_contents(ty, address);
                emitter.leave_cleanup();
            } else {
                emitter.clone_contents(ty, address);
            }
            generator.builder.build_return(None).expect("ret");
        }
    }
}

struct Emitter<'g, 'ctx, 'm, 'a> {
    generator: &'g Generator<'ctx, 'm, 'a>,
    function: FunctionValue<'ctx>,
    entry: inkwell::basic_block::BasicBlock<'ctx>,
    /// In drop glue: once a drop it runs panics, the rest run as cleanup, so
    /// a later `fn drop` doesn't stop at its first call. Set once this glue
    /// has entered cleanup.
    entered: Option<PointerValue<'ctx>>,
}

impl<'ctx> Emitter<'_, 'ctx, '_, '_> {
    fn after_call(&self) {
        let Some(entered) = self.entered else { return };
        let g = self.generator;
        let enter = g.block(self.function);
        let resume = g.block(self.function);
        g.branch_if_unwinding(enter, resume);
        g.builder.position_at_end(enter);
        g.call_cleanup("paco_rt_cleanup_begin");
        g.store(entered, 0, g.i8().const_int(1, false).into());
        g.builder.build_unconditional_branch(resume).expect("br");
        g.builder.position_at_end(resume);
    }

    fn leave_cleanup(&self) {
        let Some(entered) = self.entered else { return };
        let g = self.generator;
        let leave = g.block(self.function);
        let done = g.block(self.function);
        g.branch_if(g.load(g.i8().into(), entered, 0).into_int_value(), leave, done);
        g.builder.position_at_end(leave);
        g.call_cleanup("paco_rt_cleanup_end");
        g.builder.build_unconditional_branch(done).expect("br");
        g.builder.position_at_end(done);
    }

    fn glue_fn(&self, ty: &Type, is_drop: bool) -> Option<FunctionValue<'ctx>> {
        self.generator.glue.get(ty).map(|&(drop, clone)| if is_drop { drop } else { clone })
    }

    fn each_owned_field(&self, fields: Vec<(Type, u64)>, address: PointerValue<'ctx>, is_drop: bool) {
        let g = self.generator;
        for (field_ty, offset) in fields {
            if let Some(function) = self.glue_fn(&field_ty, is_drop) {
                g.call(function, &[g.offset(address, offset as i64).into()]);
                self.after_call();
            }
        }
    }

    fn each_variant(&self, ty: &Type, address: PointerValue<'ctx>, is_drop: bool) {
        let g = self.generator;
        let Type::Enum(name, args) = ty else { return };
        let tag = g.load(g.i64().into(), address, 0).into_int_value();
        let exit = g.block(self.function);
        for (index, fields) in g.layouts.enum_variants(name, args) {
            if !fields.iter().any(|(field_ty, _)| g.glue.contains_key(field_ty)) {
                continue;
            }
            let matched = g.block(self.function);
            let next = g.block(self.function);
            let is_variant = g.builder.build_int_compare(IntPredicate::EQ, tag, g.int(index as i64), "").expect("icmp");
            g.builder.build_conditional_branch(is_variant, matched, next).expect("br");
            g.builder.position_at_end(matched);
            self.each_owned_field(fields, address, is_drop);
            g.builder.build_unconditional_branch(exit).expect("br");
            g.builder.position_at_end(next);
        }
        g.builder.build_unconditional_branch(exit).expect("br");
        g.builder.position_at_end(exit);
    }

    fn each_array_element(&self, array: &Type, elem: &Type, address: PointerValue<'ctx>, is_drop: bool) {
        let Some(function) = self.glue_fn(elem, is_drop) else { return };
        let len = self.generator.int(paco_mir::arrays::elements(array) as i64);
        self.each_element(address, len, element_size(elem, self.generator.layouts), function);
    }

    fn each_element(
        &self,
        data: PointerValue<'ctx>,
        len: IntValue<'ctx>,
        elem_size: u64,
        function: FunctionValue<'ctx>,
    ) {
        let g = self.generator;
        let counter = g.entry_alloca(self.entry, 8, 8);
        g.store(counter, 0, g.int(0).into());
        let header = g.block(self.function);
        let body = g.block(self.function);
        let exit = g.block(self.function);
        g.builder.build_unconditional_branch(header).expect("br");
        g.builder.position_at_end(header);
        let current = g.load(g.i64().into(), counter, 0).into_int_value();
        let more = g.builder.build_int_compare(IntPredicate::SLT, current, len, "").expect("icmp");
        g.builder.build_conditional_branch(more, body, exit).expect("br");
        g.builder.position_at_end(body);
        let offset = g.builder.build_int_mul(current, g.int(elem_size as i64), "").expect("mul");
        g.call(function, &[g.offset_by(data, offset).into()]);
        self.after_call();
        let next = g.builder.build_int_add(current, g.int(1), "").expect("add");
        g.store(counter, 0, next.into());
        g.builder.build_unconditional_branch(header).expect("br");
        g.builder.position_at_end(exit);
    }

    /// Adjusts the reference count of the non-null shared block `counted`
    /// points at, calling `release` when a drop brings it to zero.
    /// Runs `counted` unless `env` is null, or an environment that no
    /// reference count frees: a stack slot or a static.
    fn unless_static(&self, env: PointerValue<'ctx>, counted: impl FnOnce()) {
        let g = self.generator;
        let live = g.block(self.function);
        let owned = g.block(self.function);
        let exit = g.block(self.function);
        let is_live = g.builder.build_is_not_null(env, "").expect("icmp");
        g.builder.build_conditional_branch(is_live, live, exit).expect("br");
        g.builder.position_at_end(live);
        let count = g.load(g.i64().into(), g.offset(env, -CLOSURE_HEADER), 0).into_int_value();
        let is_static =
            g.builder.build_int_compare(IntPredicate::EQ, count, g.int(STATIC_ENV_COUNT), "").expect("icmp");
        g.builder.build_conditional_branch(is_static, exit, owned).expect("br");
        g.builder.position_at_end(owned);
        counted();
        g.builder.build_unconditional_branch(exit).expect("br");
        g.builder.position_at_end(exit);
    }

    fn refcounted(
        &self,
        pointer: PointerValue<'ctx>,
        header_offset: i64,
        atomic: bool,
        is_drop: bool,
        release: impl FnOnce(PointerValue<'ctx>),
    ) {
        let g = self.generator;
        let live = g.block(self.function);
        let exit = g.block(self.function);
        let is_live = g.builder.build_is_not_null(pointer, "").expect("icmp");
        g.builder.build_conditional_branch(is_live, live, exit).expect("br");
        g.builder.position_at_end(live);
        let header = g.offset(pointer, header_offset);
        if is_drop {
            let previous = g.add_to_count(header, -1, atomic);
            let last = g.builder.build_int_compare(IntPredicate::EQ, previous, g.int(1), "").expect("icmp");
            let release_block = g.block(self.function);
            g.builder.build_conditional_branch(last, release_block, exit).expect("br");
            g.builder.position_at_end(release_block);
            release(header);
        } else {
            g.add_to_count(header, 1, atomic);
        }
        g.builder.build_unconditional_branch(exit).expect("br");
        g.builder.position_at_end(exit);
    }

    /// Drops `value` with the glue whose address, null for none, is stored
    /// at `slot`.
    fn drop_through(&self, slot: PointerValue<'ctx>, value: PointerValue<'ctx>) {
        let g = self.generator;
        let drop_fn = g.as_ptr(g.load(g.ptr().into(), slot, 0));
        let owns = g.block(self.function);
        let done = g.block(self.function);
        let has_drop = g.builder.build_is_not_null(drop_fn, "").expect("icmp");
        g.builder.build_conditional_branch(has_drop, owns, done).expect("br");
        g.builder.position_at_end(owns);
        let glue_type = g.context.void_type().fn_type(&[g.ptr().into()], false);
        g.builder.build_indirect_call(glue_type, drop_fn, &[value.into()], "").expect("call");
        self.after_call();
        g.builder.build_unconditional_branch(done).expect("br");
        g.builder.position_at_end(done);
    }

    /// Drops the value at `value` with the glue in the vtable of the trait
    /// object at `address`.
    fn drop_object_value(&self, address: PointerValue<'ctx>, value: PointerValue<'ctx>) {
        let g = self.generator;
        let vtable = g.load(g.ptr().into(), address, i64::from(OBJECT_VTABLE_OFFSET));
        self.drop_through(g.as_ptr(vtable), value);
    }

    /// Runs `then` on the owning pointer stored at `address`, unless it was
    /// moved out.
    fn if_live(&self, address: PointerValue<'ctx>, then: impl FnOnce(PointerValue<'ctx>)) {
        let g = self.generator;
        let pointer = g.as_ptr(g.load(g.ptr().into(), address, 0));
        let live = g.block(self.function);
        let exit = g.block(self.function);
        let is_live = g.builder.build_is_not_null(pointer, "").expect("icmp");
        g.builder.build_conditional_branch(is_live, live, exit).expect("br");
        g.builder.position_at_end(live);
        then(pointer);
        g.builder.build_unconditional_branch(exit).expect("br");
        g.builder.position_at_end(exit);
    }

    fn drop_contents(&self, ty: &Type, address: PointerValue<'ctx>) {
        let g = self.generator;
        if let Some((_, release)) = handle_fns(ty, g.layouts) {
            let handle = g.load(g.i64().into(), address, 0);
            g.call_runtime(release, &[handle], None);
            self.after_call();
            return;
        }
        if let Some(guard) = CellGuard::of(ty) {
            let cell = g.as_ptr(g.load(g.ptr().into(), address, 0));
            match guard.release() {
                CellRelease::Reader => {
                    let readers = g.load(g.i64().into(), cell, i64::from(CELL_LOCK_OFFSET)).into_int_value();
                    let left = g.builder.build_int_sub(readers, g.int(1), "").expect("sub");
                    g.store(cell, i64::from(CELL_LOCK_OFFSET), left.into());
                }
                CellRelease::Writer => g.store(cell, i64::from(CELL_LOCK_OFFSET), g.int(0).into()),
                CellRelease::Unlock(unlock) => g.call_unlock(cell, unlock),
            }
            return;
        }
        match ty {
            Type::Fn(..) => {
                let env = g.as_ptr(g.load(g.ptr().into(), address, 0));
                self.unless_static(env, || {
                    self.refcounted(env, -CLOSURE_HEADER, true, true, |header| {
                        self.drop_through(g.offset(env, i64::from(CLOSURE_DROP_FN)), env);
                        g.call_runtime("paco_free", &[header.into()], None);
                    })
                });
            }
            Type::String | Type::Slice(_) => {
                let data = g.as_ptr(g.load(g.ptr().into(), address, 0));
                if let Type::Slice(elem) = ty
                    && let Some(elem_drop) = self.glue_fn(elem, true)
                {
                    let len = g.load(g.i64().into(), address, 8).into_int_value();
                    self.each_element(data, len, element_size(elem, g.layouts), elem_drop);
                }
                g.call_runtime("paco_free", &[data.into()], None);
            }
            _ if let Some(inner) = boxed(ty, g.layouts) => self.if_live(address, |pointer| {
                if let Some(inner_drop) = self.glue_fn(inner, true) {
                    g.call(inner_drop, &[pointer.into()]);
                    self.after_call();
                }
                g.call_runtime("paco_free", &[pointer.into()], None);
            }),
            _ if dyn_owner(ty) == Some(paco_types::BOX) => self.if_live(address, |pointer| {
                self.drop_object_value(address, pointer);
                g.call_runtime("paco_free", &[pointer.into()], None);
            }),
            // Resuming with no place for an item drops what the body holds.
            _ if is_generator(ty, g.layouts) => self.if_live(address, |block| {
                let resume = g.as_ptr(g.load(g.ptr().into(), block, i64::from(RESUME_OFFSET)));
                let resume_type = g.context.i8_type().fn_type(&[g.ptr().into(), g.ptr().into()], false);
                let no_place = g.ptr().const_null();
                g.builder.build_indirect_call(resume_type, resume, &[block.into(), no_place.into()], "").expect("call");
                self.after_call();
                g.call_runtime("paco_free", &[block.into()], None);
            }),
            _ if is_cell(ty, g.layouts) || dyn_owner(ty).is_some() => {
                let cell = g.as_ptr(g.load(g.ptr().into(), address, 0));
                self.refcounted(cell, 0, crosses_tasks(ty), true, |cell| {
                    if dyn_owner(ty).is_some() {
                        self.drop_object_value(address, g.offset(cell, i64::from(CELL_VALUE_OFFSET)));
                    } else if let Type::Struct(_, args) = ty
                        && let Some(inner_drop) = args.first().and_then(|inner| self.glue_fn(inner, true))
                    {
                        g.call(inner_drop, &[g.offset(cell, i64::from(CELL_VALUE_OFFSET)).into()]);
                        self.after_call();
                    }
                    g.call_runtime("paco_free", &[cell.into()], None);
                });
            }
            Type::Enum(..) => self.each_variant(ty, address, true),
            Type::Array(args) => self.each_array_element(ty, &args[0], address, true),
            _ => self.each_owned_field(glue_fields(ty, g.layouts), address, true),
        }
    }

    fn clone_contents(&self, ty: &Type, address: PointerValue<'ctx>) {
        let g = self.generator;
        if let Some((retain, _)) = handle_fns(ty, g.layouts) {
            let handle = g.load(g.i64().into(), address, 0);
            g.call_runtime(retain, &[handle], None);
            return;
        }
        match ty {
            Type::Fn(..) => {
                let env = g.as_ptr(g.load(g.ptr().into(), address, 0));
                self.unless_static(env, || self.refcounted(env, -CLOSURE_HEADER, true, false, |_| {}));
            }
            Type::String | Type::Slice(_) => {
                let data = g.as_ptr(g.load(g.ptr().into(), address, 0));
                let len = g.load(g.i64().into(), address, 8).into_int_value();
                let elem_size = match ty {
                    Type::Slice(elem) => element_size(elem, g.layouts),
                    _ => 1,
                };
                let bytes = g.builder.build_int_mul(len, g.int(elem_size as i64), "").expect("mul");
                let align = match ty {
                    Type::Slice(elem) => g.layouts.align_of(elem),
                    _ => 1,
                };
                let copy = if align > ALLOCATOR_ALIGN {
                    g.zeroed(len.into(), elem_size as i64, align, 0)
                } else {
                    g.call_runtime("paco_alloc", &[bytes.into()], Some(g.ptr().into())).expect("paco_alloc")
                };
                let copy = g.as_ptr(copy);
                g.builder.build_memcpy(copy, 1, data, 1, bytes).expect("memcpy");
                g.store(address, 0, copy.into());
                if let Type::Slice(elem) = ty
                    && let Some(elem_clone) = self.glue_fn(elem, false)
                {
                    self.each_element(copy, len, elem_size, elem_clone);
                }
            }
            _ if let Some(inner) = boxed(ty, g.layouts) => self.if_live(address, |pointer| {
                let size = element_size(inner, g.layouts);
                let align = g.layouts.align_of(inner);
                let copy = g.as_ptr(g.zeroed(g.int(1).into(), size.max(1) as i64, align, 0));
                g.memcpy(copy, pointer, size);
                g.store(address, 0, copy.into());
                if let Some(inner_clone) = self.glue_fn(inner, false) {
                    g.call(inner_clone, &[copy.into()]);
                }
            }),
            // The type checker rejects every clone that would get here; a null
            // pointer owns nothing.
            _ if dyn_owner(ty) == Some(paco_types::BOX) || is_generator(ty, g.layouts) => {
                g.store(address, 0, g.ptr().const_null().into())
            }
            _ if is_cell(ty, g.layouts) || dyn_owner(ty).is_some() => {
                let cell = g.as_ptr(g.load(g.ptr().into(), address, 0));
                self.refcounted(cell, 0, crosses_tasks(ty), false, |_| {});
            }
            Type::Enum(..) => self.each_variant(ty, address, false),
            Type::Array(args) => self.each_array_element(ty, &args[0], address, false),
            _ => self.each_owned_field(glue_fields(ty, g.layouts), address, false),
        }
    }
}
