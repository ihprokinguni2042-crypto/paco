use paco_mir::placement::Placement;
use paco_mir::{Body, Local, Place, Statement, Terminator, TypeLayouts};
use paco_types::Type;

use crate::share_exits::lower_and;

const DECLS: &str = "struct Pair { a: string, b: string }
#[derive(Copy, Clone)]
struct Point { x: i64, y: i64, z: i64 }
enum Two { Both(Pair, Pair), One(Pair) }
fn joined(one: Pair, two: &Pair) -> Pair { one }
fn moved(point: Point, by: &Point) -> Point { point }";

fn needs_drop(ty: &Type) -> bool {
    match ty {
        Type::String => true,
        Type::Struct(name, _) => name == "Pair",
        Type::Enum(..) => true,
        _ => false,
    }
}

fn place<R>(source: &str, look: impl FnOnce(&Body, &Placement, &TypeLayouts<'_>) -> R) -> R {
    let mut found = None;
    lower_and(&format!("{DECLS}\n{source}"), |bodies, layouts| {
        paco_mir::forward_moves(bodies);
        let body = &bodies[0].1;
        found = Some(look(body, &Placement::of(body, layouts, needs_drop), layouts));
    });
    found.expect("`lower_and` calls what it is given")
}

/// Whether each write of the whole variable `name` may be in place, in order.
fn writes_in_place(source: &str, name: &str) -> Vec<bool> {
    place(source, |body, placement, _| {
        let named = |place: &Place| matches!(place, Place::Local(local) if body.locals[local.0 as usize].name.as_deref() == Some(name));
        let mut writes = Vec::new();
        for (index, block) in body.blocks.iter().enumerate() {
            for (at, statement) in block.statements.iter().enumerate() {
                if matches!(statement, Statement::Assign(place, _) if named(place)) {
                    writes.push(placement.in_place.contains(&(index, at)));
                }
            }
            if block.terminator.destination().is_some_and(named) {
                writes.push(placement.in_place.contains(&(index, block.statements.len())));
            }
        }
        writes
    })
}

#[test]
fn a_variable_is_filled_in_place_until_it_holds_something_to_drop() {
    let source = "fn f(one: Pair, two: Pair) {
        let mut kept = joined(one, &two);
        kept = joined(two, &Pair { a: \"\", b: \"\" });
    }";
    assert_eq!(writes_in_place(source, "kept"), [true, false]);
}

#[test]
fn a_value_that_reads_its_target_is_built_elsewhere() {
    let source = "fn f(start: Point) {
        let mut point = start;
        point = Point { x: point.y, y: point.x, z: 0 };
        point = Point { x: 1, y: 2, z: 3 };
    }";
    assert_eq!(writes_in_place(source, "point"), [true, false, true]);
    let source = "fn f(start: Point) { let mut point = start; point = moved(start, &point); }";
    assert_eq!(writes_in_place(source, "point"), [true, false]);
}

#[test]
fn returned_locals_share_the_slot_of_the_caller_only_if_they_never_meet() {
    let returned = |source: &str| {
        place(source, |body, placement, _| {
            let names = placement.returned.iter().map(|local| body.locals[local.0 as usize].name.clone());
            names.flatten().collect::<Vec<_>>()
        })
    };
    let apart = "fn f(one: Pair, two: Pair, first: bool) -> Pair {
        if first { let a = joined(one, &two); return a; }
        let b = joined(two, &one);
        return b;
    }";
    let mut names = returned(apart);
    names.sort();
    assert_eq!(names, ["a", "b"]);
    let together = "fn f(one: Pair, two: Pair, first: bool) -> Pair {
        let a = one;
        let b = two;
        if first { return a; }
        return b;
    }";
    assert_eq!(returned(together).len(), 1);
}

#[test]
fn only_a_payload_that_is_all_its_local_owns_empties_it() {
    let emptied = |variant: &str, index: usize| {
        place("fn f(two: Two) {}", |body, placement, layouts| {
            let base = Box::new(Place::Local(Local(0)));
            let payload = Place::VariantField { base, variant: variant.to_string(), index };
            placement.emptied(body, &payload, layouts, needs_drop)
        })
    };
    assert_eq!(emptied("One", 0), Some(Local(0)));
    assert_eq!(emptied("Both", 1), None);
}

#[test]
fn a_body_without_aggregates_places_nothing() {
    place("fn f(n: i64) -> i64 { n + 1 }", |body, placement, _| {
        assert!(matches!(body.blocks[0].terminator, Terminator::Return(_)));
        assert!(placement.in_place.is_empty() && placement.returned.is_empty());
    });
}
