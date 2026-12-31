//! Lowers only the functions of a program that an edit changes the code of,
//! and those in the same groups (architecture.md §18.4). The last build's
//! [`Plan`] says what the rest of the program is.

use std::collections::{BTreeSet, HashMap, HashSet};

use paco_codegen_cranelift::{group_count, group_of};
use paco_diag::Reporter;
use paco_mir::{Body, DEFAULT_MAX_INSTANTIATIONS_PER_METHOD, Fingerprint, Profile, name_outlined};
use paco_span::{Definition, SourceMap};
use paco_syntax::ast::{FnDecl, Module};
use paco_types::Type;

use crate::ModuleContext;
use crate::lowering::{
    ComptimeOutput, Declared, Lowered, Session, evaluate_sites, finish, report_instances, test_assert_source_text,
    type_decls,
};
use crate::plan::{self, Instance, Outline, Plan, Source};

/// Why the program can't be lowered with what was read of it: it needs the
/// bodies of these too, or all of them when there are none.
pub type Missing = HashSet<Definition>;

/// Lowers the functions that `changed` changes the code of, and the
/// declarations of those that they refer to.
pub fn lower(
    contexts: &[ModuleContext<'_>],
    layouts: &paco_mir::TypeLayouts<'_>,
    externs: &[(String, Vec<Type>, Type)],
    modules: &[&Module],
    sources: &SourceMap,
    plan: &Plan,
    changed: &HashSet<Definition>,
) -> Result<Lowered, Missing> {
    let every = |_| Missing::new();
    if !plan.holds(changed, sources) || contexts.iter().any(|context| context.typed.names_dimensions()) {
        return Err(Missing::new());
    }
    // What is wrong with the lowered program is reported by a build of all of it.
    let mut reporter = Reporter::new();
    let text = test_assert_source_text(modules, sources);
    let session = |text| Session::with_source_text(contexts, layouts, Profile::Debug, text);
    let evaluation = session(text.clone());
    let mut lowered = Part::lower(&evaluation, plan, changed)?;
    if !evaluation.instantiations.has_comptime_sites() {
        return finish(&evaluation, lowered, layouts, externs, &mut reporter).map_err(every);
    }
    report_instances(&evaluation, &lowered.bodies, layouts, &mut reporter).map_err(every)?;
    let (structs, enums) = type_decls(modules);
    let names = externs.iter().map(|(name, ..)| name.clone()).collect();
    let program = paco_comptime::Program { layouts, externs: names, structs, enums };
    let sites = evaluation.instantiations.take_comptime_sites();
    if sites.iter().any(|site| site.key.0.is_some()) {
        return Err(Missing::new());
    }
    // It lowers the initializers. A function may be one that wasn't read.
    let constants = session(text.clone());
    let mut output = ComptimeOutput::default();
    let values = evaluate_sites(&constants, sites, Vec::new(), &program, &mut reporter, &mut output);
    let (values, calls_functions) = values.map_err(every)?;
    if calls_functions {
        return Err(Missing::new());
    }
    let session = session(text);
    session.instantiations.set_comptime_values(values);
    lowered = Part::lower(&session, plan, changed)?;
    finish(&session, lowered, layouts, externs, &mut reporter).map_err(every)
}

/// A function of the program: one of the plan, or an instance that is new.
struct Function {
    instance: Instance,
    /// Its place in the plan.
    last: Option<usize>,
    definition: Definition,
    groups: Vec<u32>,
    requests: Vec<usize>,
    /// Its code isn't what it was.
    is_changed: bool,
    bodies: Option<Vec<(String, Body)>>,
}

struct Part<'p, 's, 'm> {
    session: &'p Session<'s, 'm>,
    plan: &'p Plan,
    /// The functions that aren't generic, by name.
    named: HashMap<String, (&'m FnDecl, &'s ModuleContext<'m>)>,
    functions: Vec<Function>,
    /// The place in `functions` of each instance of a generic function.
    instances: HashMap<Instance, usize>,
    affected: BTreeSet<u32>,
    drops: HashMap<Type, Vec<Instance>>,
}

impl<'p, 's, 'm> Part<'p, 's, 'm> {
    fn lower(session: &'p Session<'s, 'm>, plan: &'p Plan, changed: &HashSet<Definition>) -> Result<Lowered, Missing> {
        let named = session.functions().into_iter().map(|(name, function, context)| (name, (function, context)));
        let functions = plan.origins.iter().enumerate().map(|(last, origin)| Function {
            instance: origin.instance.clone(),
            last: Some(last),
            definition: origin.definition,
            groups: origin.symbols.iter().map(|symbol| group_of(&symbol.name, plan.count)).collect(),
            requests: origin.requests.clone(),
            is_changed: changed.contains(&origin.definition),
            bodies: None,
        });
        let functions: Vec<_> = functions.collect();
        let generic = functions.iter().enumerate().filter(|(_, function)| !function.instance.1.is_empty());
        let mut part = Self {
            session,
            plan,
            named: named.collect(),
            instances: generic.map(|(place, function)| (function.instance.clone(), place)).collect(),
            affected: functions
                .iter()
                .filter(|function| function.is_changed)
                .flat_map(|function| &function.groups)
                .copied()
                .collect(),
            functions,
            drops: HashMap::new(),
        };
        let is_used = part.lower_affected()?;
        let used =
            || part.functions.iter().zip(&is_used).filter(|(_, is_used)| **is_used).map(|(function, _)| function);
        if group_count(used().map(|function| function.groups.len()).sum()) != plan.count
            || used().any(|function| !function.instance.1.iter().all(plan::can_encode))
        {
            return Err(Missing::new());
        }
        let declared = part.declare(&is_used)?;
        Ok(part.finish(&is_used, declared))
    }

    /// Lowers every function of the groups that change, and says which
    /// functions the program still has.
    fn lower_affected(&mut self) -> Result<Vec<bool>, Missing> {
        let mut is_used: Vec<bool> = vec![true; self.functions.len()];
        loop {
            let to_lower: Vec<usize> = (0..self.functions.len())
                .filter(|place| {
                    let function = &self.functions[*place];
                    is_used[*place]
                        && function.bodies.is_none()
                        && (function.is_changed || function.groups.iter().any(|group| self.affected.contains(group)))
                })
                .collect();
            if to_lower.is_empty() {
                return Ok(is_used);
            }
            let mut missing = Missing::new();
            for place in to_lower {
                self.lower_function(place, &mut missing)?;
            }
            if !missing.is_empty() {
                return Err(missing);
            }
            let was_used = std::mem::replace(&mut is_used, self.used());
            for (place, function) in self.functions.iter().enumerate() {
                if is_used[place] != was_used.get(place).copied().unwrap_or(false) {
                    self.affected.extend(&function.groups);
                }
            }
        }
    }

    /// Which functions the ones that aren't generic reach.
    fn used(&self) -> Vec<bool> {
        let mut used = vec![false; self.functions.len()];
        let roots = self.functions.iter().enumerate().filter(|(_, function)| function.instance.1.is_empty());
        let mut pending: Vec<usize> = roots.map(|(place, _)| place).collect();
        while let Some(place) = pending.pop() {
            if !std::mem::replace(&mut used[place], true) {
                pending.extend(&self.functions[place].requests);
            }
        }
        used
    }

    fn declaration(&self, (name, args): &Instance) -> Result<Declared<'s, 'm>, Missing> {
        if !args.is_empty() {
            return self.session.instance(name, args).ok_or_else(Missing::new);
        }
        let (function, context) = self.named.get(name).ok_or_else(Missing::new)?;
        Ok((function, context, HashMap::new(), Vec::new()))
    }

    /// The function at `place` with what was outlined from it, under the
    /// symbols they have in the program.
    fn bodies(&self, instance: &Instance) -> Result<Vec<(String, Body)>, Missing> {
        let (function, context, substitutions, hidden) = self.declaration(instance)?;
        let (name, args) = instance;
        let symbol = if args.is_empty() {
            self.session.symbol(name, function, context)
        } else {
            self.session.check_callbacks(function, context, &substitutions);
            paco_mir::mangled_name(name, args)
        };
        let (body, outlined) = self.session.lower(function, context, &substitutions, &hidden);
        let mut bodies = vec![(symbol, body)];
        bodies.extend(outlined);
        name_outlined(&mut bodies);
        Ok(bodies)
    }

    /// Lowers the function at `place`, or adds it to `missing` when its body
    /// wasn't read.
    fn lower_function(&mut self, place: usize, missing: &mut Missing) -> Result<(), Missing> {
        let instance = self.functions[place].instance.clone();
        if self.declaration(&instance)?.0.is_unread {
            missing.insert(self.functions[place].definition);
            return Ok(());
        }
        self.session.instantiations.take_requests();
        let bodies = self.bodies(&instance)?;
        if self.functions[place].is_changed {
            let mut requests = self.session.instantiations.take_requests();
            self.session.request_drops(&bodies, &mut self.drops, &mut requests);
            let requests: Result<BTreeSet<usize>, Missing> =
                requests.into_iter().map(|instance| self.place_of(instance)).collect();
            let groups: Vec<u32> = bodies.iter().map(|(name, _)| group_of(name, self.plan.count)).collect();
            self.affected.extend(&groups);
            let function = &mut self.functions[place];
            (function.requests, function.groups) = (requests?.into_iter().collect(), groups);
        }
        self.functions[place].bodies = Some(bodies);
        Ok(())
    }

    /// The place of an instance, which gets one if it is new.
    fn place_of(&mut self, instance: Instance) -> Result<usize, Missing> {
        if let Some(place) = self.instances.get(&instance) {
            return Ok(*place);
        }
        // A build of the whole program says that there are too many.
        if self.instances.keys().filter(|(name, _)| *name == instance.0).count() + 1
            >= DEFAULT_MAX_INSTANTIATIONS_PER_METHOD
        {
            return Err(Missing::new());
        }
        let place = self.functions.len();
        self.functions.push(Function {
            definition: self.declaration(&instance)?.0.body.span.anchor(),
            instance: instance.clone(),
            last: None,
            groups: Vec::new(),
            requests: Vec::new(),
            is_changed: true,
            bodies: None,
        });
        self.instances.insert(instance, place);
        Ok(place)
    }

    /// The functions that the lowered ones refer to, and each `drop`, which
    /// only generated code does.
    fn declare(&self, is_used: &[bool]) -> Result<Vec<(String, Body)>, Missing> {
        let mut called = Fingerprint::new();
        let lowered = self.functions.iter().filter_map(|function| function.bodies.as_ref()).flatten();
        lowered.for_each(|(_, body)| called.body(body, |_| false));
        let mut declared = Vec::new();
        for (function, is_used) in self.functions.iter().zip(is_used) {
            let (Some(last), None) = (function.last, &function.bodies) else { continue };
            let symbols = &self.plan.origins[last].symbols;
            let is_drop = function.instance.0.ends_with("::drop");
            if *is_used && (is_drop || symbols.iter().any(|symbol| called.functions().contains(&symbol.name))) {
                declared.extend(self.bodies(&function.instance)?);
            }
        }
        Ok(declared)
    }

    fn finish(self, is_used: &[bool], declared: Vec<(String, Body)>) -> Lowered {
        let mut places = Vec::new();
        let mut next = 0;
        for is_used in is_used {
            places.push(next);
            next += usize::from(*is_used);
        }
        let mut bodies = Vec::new();
        let mut origins = Vec::new();
        for (function, _) in self.functions.into_iter().zip(is_used).filter(|(_, is_used)| **is_used) {
            let start = bodies.len();
            bodies.extend(function.bodies.into_iter().flatten());
            let source = match function.last {
                Some(last) if !function.is_changed => Source::Kept(last),
                _ => Source::Lowered(start..bodies.len()),
            };
            let requests = function.requests.iter().map(|place| places[*place]).collect();
            origins.push((function.instance, function.definition, requests, source));
        }
        bodies.extend(declared);
        let outline = Outline { origins, affected: Some(self.affected) };
        Lowered { bodies, differentiated: false, outline: Some(outline) }
    }
}
