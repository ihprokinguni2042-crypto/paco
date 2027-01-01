//! Gives every module of the program one name.
//!
//! Every pass after parsing finds an imported item by its module's name, but
//! a file may bind the module to another one (`use n as q`), and two modules
//! in different directories may be called the same. So before the program is
//! checked, each path is rewritten to start with its module's own name, which
//! is made unique (`util$2`) when another module has it. Nobody sees the
//! longer name: `Reporter::write_names` shows the module's path (`other::util`).

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

use paco_syntax::ast::{
    Attribute, AttributeArg, Expr, FnDecl, Item, Module, MutVisit, Pat, Ty, UNIQUE_NAME_MARKER, UseDecl, walk_expr_mut,
    walk_fn_decl_mut, walk_item_mut, walk_pat_mut, walk_ty_mut,
};

use super::DiscoveredFile;

/// The name a `use` declaration binds its module to in its file.
pub(crate) fn bound_name(decl: &UseDecl) -> &String {
    decl.alias.as_ref().unwrap_or_else(|| decl.path.last().expect("use path is never empty"))
}

/// Rewrites every module path in the program to start with its module's
/// unique name, and returns each new name with the one it stands for.
/// `entry_uses` is the file each `use` of `entry` names, in order.
pub(crate) fn resolve_imports(
    entry: &mut Module,
    entry_uses: &[PathBuf],
    discovered: &mut [DiscoveredFile],
) -> Vec<(String, String)> {
    let written = make_unique(discovered);
    let names: HashMap<PathBuf, String> =
        discovered.iter().map(|file| (file.path.clone(), file.qualifier.clone())).collect();
    rewrite(entry, entry_uses, &names, None);
    for file in discovered {
        let own = file.module.name.as_mut().filter(|decl| decl.name != file.qualifier).map(|decl| {
            let written = std::mem::replace(&mut decl.name, file.qualifier.clone());
            (written, file.qualifier.clone())
        });
        rewrite(&mut file.module, &file.uses, &names, own);
    }
    written
}

/// The standard library keeps its names, since the compiler knows some.
fn make_unique(discovered: &mut [DiscoveredFile]) -> Vec<(String, String)> {
    let mut taken: HashSet<String> =
        discovered.iter().filter(|file| file.is_std).map(|file| file.qualifier.clone()).collect();
    taken.insert("core".to_string());
    let mut written = Vec::new();
    for file in discovered.iter_mut().filter(|file| !file.is_std) {
        if taken.insert(file.qualifier.clone()) {
            continue;
        }
        let unique = (2..)
            .map(|index| format!("{}{UNIQUE_NAME_MARKER}{index}", file.qualifier))
            .find(|name| taken.insert(name.clone()))
            .expect("some index is free");
        written.push((unique.clone(), file.use_path.clone()));
        file.qualifier = unique;
    }
    written
}

fn rewrite(module: &mut Module, uses: &[PathBuf], names: &HashMap<PathBuf, String>, own: Option<(String, String)>) {
    let mut heads: HashMap<String, String> = own.into_iter().collect();
    let mut imported = HashSet::new();
    let mut uses = uses.iter();
    module.items.retain_mut(|item| {
        let Item::Use(decl) = item else { return true };
        // Only an editor's analysis goes on after a `use` that names no module.
        let Some(name) = uses.next().and_then(|file| names.get(file)) else { return false };
        heads.insert(bound_name(decl).clone(), name.clone());
        decl.alias = None;
        decl.path.last_mut().expect("use path is never empty").clone_from(name);
        imported.insert(name.clone())
    });
    heads.retain(|written, name| written != name);
    if !heads.is_empty() {
        Rewriter { heads }.visit_module_mut(module);
    }
}

struct Rewriter {
    /// Each module's name in the program, by its name in this one.
    heads: HashMap<String, String>,
}

impl Rewriter {
    /// Rewrites the module `path` starts with. A path of one segment names an
    /// item of this module.
    fn path(&self, path: &mut [String]) {
        if let [head, _, ..] = path {
            self.head(head);
        }
    }

    fn head(&self, head: &mut String) {
        if let Some(name) = self.heads.get(head) {
            head.clone_from(name);
        }
    }

    fn attrs(&self, attrs: &mut [Attribute]) {
        for arg in attrs.iter_mut().flat_map(|attr| &mut attr.args) {
            if let AttributeArg::Path(path, _) | AttributeArg::Assign(_, path, _) = arg {
                self.path(path);
            }
        }
    }
}

impl MutVisit for Rewriter {
    fn visit_item_mut(&mut self, item: &mut Item) {
        match item {
            Item::Struct(decl) => self.attrs(&mut decl.attrs),
            Item::Enum(decl) => self.attrs(&mut decl.attrs),
            _ => {}
        }
        walk_item_mut(self, item);
    }

    fn visit_fn_decl_mut(&mut self, function: &mut FnDecl) {
        self.attrs(&mut function.attrs);
        walk_fn_decl_mut(self, function);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        // `q::one()`: the module is all there is before the function.
        if let Expr::AssociatedCall { ty: Ty::Path(path, _), .. } = expr
            && let [head] = path.as_mut_slice()
        {
            self.head(head);
        }
        walk_expr_mut(self, expr);
    }

    fn visit_ty_mut(&mut self, ty: &mut Ty) {
        if let Ty::Path(path, _) | Ty::Generic { path, .. } | Ty::Dyn { trait_path: path, .. } = ty {
            self.path(path);
        }
        walk_ty_mut(self, ty);
    }

    fn visit_pat_mut(&mut self, pattern: &mut Pat) {
        if let Pat::Struct { path, .. } | Pat::Enum { path, .. } = pattern {
            self.path(path);
        }
        walk_pat_mut(self, pattern);
    }
}
