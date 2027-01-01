//! Which variables each point of a body may still use, on some path from it.
//!
//! The source jumps only with `return`, `break` and `continue`, so the edges of
//! the control-flow graph are those of the tree. A walk from the end of the body
//! to its start follows them: each jump takes what is used where it goes, and a
//! loop takes what its next turn uses.

use paco_syntax::ast::{BinaryOp, QuoteBody, UnaryOp};

use super::*;

/// What is used on some path from a point.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Uses {
    /// Each variable with its last use in the source. One that a loop uses, its
    /// next turn may use again, so its last use is the end of the loop.
    variables: HashMap<OwnerId, Span>,
    /// What an operand that has run may borrow through: its value is used once
    /// the other operands of the expression have run.
    held: Held,
}

/// By operand and by the variable that it read.
pub(super) type HeldId = (NodeId, OwnerId);
type Held = HashMap<HeldId, Span>;

impl Uses {
    pub(super) fn variable(&self, id: OwnerId) -> Option<Span> {
        self.variables.get(&id).copied()
    }

    /// The operands that have read the variable `id`, each with its span.
    pub(super) fn held(&self, id: OwnerId) -> impl Iterator<Item = (HeldId, Span)> {
        self.held.iter().filter(move |((_, held), _)| *held == id).map(|(held, span)| (*held, *span))
    }

    pub(super) fn held_at(&self, held: &HeldId) -> Option<Span> {
        self.held.get(held).copied()
    }
}

#[derive(Debug, Default)]
pub(super) struct Liveness {
    before: NodeMap<Rc<Uses>>,
    after: NodeMap<Rc<Uses>>,
}

impl Liveness {
    pub(super) fn of_block(body: &Block, program: &Program) -> Self {
        Self::find(program, |walk| walk.block(body))
    }

    pub(super) fn of_expr(body: &Expr, program: &Program) -> Self {
        Self::find(program, |walk| walk.start(body))
    }

    fn find(program: &Program, body: impl Fn(&mut Walk)) -> Self {
        let mut walk = Walk {
            program,
            live: Rc::default(),
            dropped: Held::new(),
            returned: Rc::default(),
            loops: Vec::new(),
            turns: NodeMap::new(),
            changed: false,
            found: Self::default(),
        };
        loop {
            body(&mut walk);
            // What a loop uses is known once it has been walked, and the code
            // before the use needs it too.
            if !std::mem::take(&mut walk.changed) {
                return walk.found;
            }
            walk.live = Rc::default();
        }
    }

    /// What is used from the start of `expr` on, when code may begin there: a
    /// statement, the value of a block or a branch.
    pub(super) fn before(&self, expr: &Expr) -> Option<&Rc<Uses>> {
        self.before.get(expr)
    }

    /// What is used after `node`: a block, the condition of a loop, the body of
    /// an arm, or a `break` or `continue`, which goes on somewhere else.
    pub(super) fn after(&self, node: impl Node) -> Option<&Rc<Uses>> {
        self.after.get(node)
    }
}

/// Where the jumps of a loop go.
struct Loop {
    turn: Rc<Uses>,
    exit: Rc<Uses>,
}

struct Walk<'w, 'p> {
    program: &'w Program<'p>,
    /// What is used from the point that the walk is at.
    live: Rc<Uses>,
    /// What the operands that have run hold that a `drop` method uses. Every
    /// path drops them, one that leaves the expression too.
    dropped: Held,
    /// What is used after a `return`.
    returned: Rc<Uses>,
    loops: Vec<Loop>,
    /// What each loop uses from the start of a turn, as the last walk found it.
    turns: NodeMap<Rc<Uses>>,
    /// Some turn uses more than the last walk knew.
    changed: bool,
    found: Liveness,
}

impl Walk<'_, '_> {
    /// Walks `expr`, where code may begin.
    fn start(&mut self, expr: &Expr) {
        self.expr(expr);
        self.found.before.insert(expr, self.in_use());
    }

    fn end(&mut self, node: impl Node) {
        self.found.after.insert(node, self.in_use());
    }

    fn in_use(&self) -> Rc<Uses> {
        let mut uses = self.live.clone();
        if !self.dropped.is_empty() {
            Rc::make_mut(&mut uses).held.extend(&self.dropped);
        }
        uses
    }

    fn add(&mut self, id: OwnerId, span: Span) {
        if self.live.variable(id).is_none_or(|known| known.start() < span.start()) {
            Rc::make_mut(&mut self.live).variables.insert(id, span);
        }
    }

    fn join(&mut self, other: &Uses) {
        if !std::ptr::eq(self.live.as_ref(), other) {
            other.variables.iter().for_each(|(id, span)| self.add(*id, *span));
            if !other.held.is_empty() {
                Rc::make_mut(&mut self.live).held.extend(&other.held);
            }
        }
    }

    fn give_value(&mut self, id: OwnerId) {
        if self.live.variables.contains_key(&id) {
            Rc::make_mut(&mut self.live).variables.remove(&id);
        }
    }

    fn block(&mut self, block: &Block) {
        self.end(block);
        if let Some(tail) = &block.tail {
            self.start(tail);
        }
        for statement in block.stmts.iter().rev() {
            match statement {
                Stmt::Let(LetStmt { pattern, value, .. }) => {
                    let mut ids = HashSet::new();
                    collect_pattern_ids(pattern, &self.program.locals, &mut ids);
                    ids.into_iter().for_each(|id| self.give_value(id));
                    if let Some(value) = value {
                        self.start(value);
                    }
                }
                Stmt::Expr(expr) => self.start(expr),
                Stmt::Item(_) => {}
            }
        }
    }

    fn arms(&mut self, arms: &[MatchArm]) {
        let end = self.live.clone();
        let mut next = Rc::default();
        for arm in arms.iter().rev() {
            self.live = end.clone();
            self.end(&arm.body);
            self.start(&arm.body);
            // A guard that is false goes on to the next arm.
            self.join(&next);
            if let Some(guard) = &arm.guard {
                self.start(guard);
                // A pattern that doesn't match goes there without running it.
                self.join(&next);
            }
            next = self.live.clone();
        }
        self.live = next;
    }

    fn select(&mut self, arms: &[SelectArm], default: Option<&Block>) {
        let end = self.live.clone();
        let mut starts = Rc::default();
        for body in arms.iter().map(|arm| &arm.body).chain(default) {
            self.live = end.clone();
            self.block(body);
            self.join(&starts);
            starts = self.live.clone();
        }
        self.live = starts;
        self.all(arms.iter().map(|arm| &arm.operation));
    }

    fn turn(&mut self, whole: &Expr, span: Span, condition: Option<&Expr>, body: &Block) {
        let exit = self.live.clone();
        let turn = self.known_turn(whole);
        self.loops.push(Loop { turn: turn.clone(), exit: exit.clone() });
        self.live = turn;
        self.block(body);
        if let Some(condition) = condition {
            self.join(&exit);
            self.end(condition);
            self.start(condition);
        }
        self.loops.pop();
        self.learn_turn(whole, span);
        self.live = self.known_turn(whole);
    }

    fn known_turn(&self, whole: &Expr) -> Rc<Uses> {
        self.turns.get(whole).cloned().unwrap_or_default()
    }

    /// Keeps what is used from here on as what a turn of `whole` uses.
    fn learn_turn(&mut self, whole: &Expr, span: Span) {
        let mut turn = self.live.clone();
        let inside = |used: &Span| span.start() <= used.start() && used.start() < span.end();
        if turn.variables.values().any(inside) {
            let uses = Rc::make_mut(&mut turn).variables.values_mut();
            uses.filter(|used| inside(used)).for_each(|used| *used = end_of_span(span));
        }
        if self.turns.get(whole) != Some(&turn) {
            self.turns.insert(whole, turn);
            self.changed = true;
        }
    }

    /// The body of a closure or of a task, which runs at any point after this
    /// one, or never. A closure may be called again, like the turn of a loop.
    fn later(&mut self, whole: &Expr, span: Span, body: &Expr) {
        let after = self.live.clone();
        let loops = std::mem::take(&mut self.loops);
        let runs_again = matches!(whole, Expr::Closure { .. }) && self.program.scope_role(whole).is_none();
        if runs_again {
            self.join(&self.known_turn(whole));
        }
        let returned = std::mem::replace(&mut self.returned, self.live.clone());
        self.start(body);
        if runs_again {
            self.learn_turn(whole, span);
        }
        self.returned = returned;
        self.loops = loops;
        self.join(&after);
    }

    /// Walks operands, which run in order.
    fn all<'e>(&mut self, operands: impl IntoIterator<Item = &'e Expr>) {
        let operands: Vec<&Expr> = operands.into_iter().collect();
        let Some((last, first)) = operands.split_last() else { return };
        let outer = self.dropped.clone();
        let mut held = Vec::new();
        for operand in first {
            held.push((self.held_by(operand), self.dropped.clone()));
            if self.program.expr_types.get(*operand).is_some_and(|ty| drop_uses_borrow(ty, self.program)) {
                self.dropped.extend(held.last().into_iter().flat_map(|(held, _)| held));
            }
        }
        if held.iter().any(|(held, _)| !held.is_empty()) {
            Rc::make_mut(&mut self.live).held.extend(held.iter().flat_map(|(held, _)| held));
        }
        self.expr(last);
        for (operand, (held, dropped)) in first.iter().zip(held).rev() {
            if !held.is_empty() {
                Rc::make_mut(&mut self.live).held.retain(|key, _| !held.contains_key(key));
            }
            self.dropped = dropped;
            self.expr(operand);
        }
        self.dropped = outer;
    }

    /// What the value of `operand` may borrow through.
    fn held_by(&self, operand: &Expr) -> Held {
        let holds = self.program.expr_types.get(operand).is_some_and(|ty| is_open_or_holds(ty, self.program));
        let Some(node) = operand.node().filter(|_| holds) else { return Held::new() };
        let named = value_locals(operand, &self.program.locals).into_iter();
        named.map(|id| ((node, id), expr_span(operand))).collect()
    }

    /// The splices of a quote run in order, so the walk takes the last one first.
    fn splices(&mut self, body: &QuoteBody) {
        let mut count = 0;
        visit_splices(body, &mut |_| count += 1);
        for next in (0..count).rev() {
            let mut at = 0;
            visit_splices(body, &mut |splice| {
                if at == next {
                    self.expr(splice);
                }
                at += 1;
            });
        }
    }

    fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Ident(_, span) => {
                if let Some(id) = self.program.locals.expr(expr) {
                    self.add(OwnerId::Local(id), *span);
                }
            }
            Expr::Block(block) | Expr::Unsafe(block, _) => self.block(block),
            Expr::If { condition, then_branch, else_branch, .. } => {
                let end = self.live.clone();
                self.block(then_branch);
                let then = std::mem::replace(&mut self.live, end);
                if let Some(else_branch) = else_branch {
                    self.start(else_branch);
                }
                self.join(&then);
                self.expr(condition);
            }
            Expr::Loop { body, span } => {
                self.turn(expr, *span, None, body);
            }
            Expr::While { condition, body, span } => {
                self.turn(expr, *span, Some(condition), body);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.arms(arms);
                self.expr(scrutinee);
            }
            Expr::Select { arms, default, .. } => {
                self.select(arms, default.as_ref());
            }
            Expr::Return(value, _) => {
                self.live = self.returned.clone();
                self.all(value.as_deref());
            }
            Expr::Break(value, _) => {
                let exit = self.loops.last().map(|outer| outer.exit.clone());
                self.live = exit.unwrap_or_default();
                self.end(expr);
                self.all(value.as_deref());
            }
            Expr::Continue(_) => {
                let turn = self.loops.last().map(|outer| outer.turn.clone());
                self.live = turn.unwrap_or_default();
                self.end(expr);
            }
            Expr::Closure { body, span, .. } | Expr::Spawn { expr: body, span } => self.later(expr, *span, body),
            Expr::Assign { target, value, op, .. } => {
                match self.program.locals.expr(target).filter(|_| op.is_none()) {
                    Some(id) if matches!(target.as_ref(), Expr::Ident(..)) => {
                        self.give_value(OwnerId::Local(id));
                        self.expr(value);
                    }
                    _ => {
                        // The indexes of the place run, then the value, and the
                        // store goes through the variable last.
                        let mut early = Vec::new();
                        let root = place_root(target, &mut early);
                        self.expr(root);
                        early.push(value);
                        self.all(early);
                    }
                }
            }
            Expr::Binary { op: BinaryOp::And | BinaryOp::Or, left, right, .. } => {
                let end = self.live.clone();
                self.expr(right);
                self.join(&end);
                self.expr(left);
            }
            Expr::Binary { left, right, .. } => self.all([left.as_ref(), right]),
            Expr::Call { callee, args, .. } => {
                // `panic` and `todo`, which no path leaves.
                if self.program.expr_types.get(expr) == Some(&Type::Never) {
                    self.live = Rc::default();
                }
                self.all(std::iter::once(callee.as_ref()).chain(args));
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.all(std::iter::once(receiver.as_ref()).chain(args));
            }
            Expr::Index { base, index, .. } => {
                self.all(std::iter::once(base.as_ref()).chain(index));
            }
            Expr::AssociatedCall { args: items, .. } | Expr::Tuple(items, _) | Expr::Array(items, _) => self.all(items),
            Expr::StructLiteral { fields, .. } => self.all(fields.iter().map(|(_, value)| value)),
            Expr::Try { expr, .. } => {
                // An error leaves as a `return` does.
                let returned = self.returned.clone();
                self.join(&returned);
                self.expr(expr);
            }
            Expr::Unary { expr, .. }
            | Expr::Cast { expr, .. }
            | Expr::Borrow { expr, .. }
            | Expr::Yield(expr, _)
            | Expr::Comptime { expr, .. }
            | Expr::Splice(expr, _)
            | Expr::Field { base: expr, .. }
            | Expr::ArrayRepeat { value: expr, .. } => self.expr(expr),
            Expr::Quote(body, _) => self.splices(body),
            Expr::Literal(..) => {}
        }
    }
}

/// What the place `target` starts from, and into `early`, in the order they
/// run, the operands that are evaluated before the value stored there.
fn place_root<'e>(target: &'e Expr, early: &mut Vec<&'e Expr>) -> &'e Expr {
    match target {
        Expr::Field { base, .. } => place_root(base, early),
        Expr::Unary { expr, op: UnaryOp::Deref, .. } => place_root(expr, early),
        Expr::Index { base, index, .. } => {
            let root = place_root(base, early);
            early.extend(index);
            root
        }
        other => other,
    }
}

/// The locals that the value of `expr` may come from: those it names, without
/// the ones that only the statements of a block use.
fn value_locals(expr: &Expr, locals: &Locals) -> HashSet<OwnerId> {
    struct Sources<'a>(&'a Locals, HashSet<OwnerId>);
    impl Sources<'_> {
        fn value_of(&mut self, block: &Block) {
            let Some(tail) = &block.tail else { return };
            let mut found = value_locals(tail, self.0);
            let mut statements: Vec<_> =
                block.stmts.iter().map(|statement| statement_locals(statement, self.0)).collect();
            // A statement may store what it names in anything else that it names.
            loop {
                let (linked, rest): (Vec<_>, Vec<_>) =
                    statements.into_iter().partition(|named| !named.is_disjoint(&found));
                if linked.is_empty() {
                    break;
                }
                found.extend(linked.into_iter().flatten());
                statements = rest;
            }
            self.1.extend(found);
        }
    }
    impl Visit for Sources<'_> {
        fn visit_expr(&mut self, expr: &Expr) {
            match expr {
                Expr::Block(block) | Expr::Unsafe(block, _) => self.value_of(block),
                Expr::If { condition, then_branch, else_branch, .. } => {
                    self.visit_expr(condition);
                    self.value_of(then_branch);
                    else_branch.iter().for_each(|branch| self.visit_expr(branch));
                }
                // The value of these is not that of a tail alone.
                Expr::Loop { .. }
                | Expr::While { .. }
                | Expr::Select { .. }
                | Expr::Closure { .. }
                | Expr::Spawn { .. } => self.1.extend(named_locals(expr, self.0)),
                _ => {
                    self.1.extend(self.0.expr(expr).map(OwnerId::Local));
                    walk_expr(self, expr);
                }
            }
        }
    }
    let mut sources = Sources(locals, HashSet::new());
    sources.visit_expr(expr);
    sources.1
}

/// The locals that `statement` names or declares.
fn statement_locals(statement: &Stmt, locals: &Locals) -> HashSet<OwnerId> {
    match statement {
        Stmt::Let(LetStmt { pattern, value, .. }) => {
            let mut named = value.as_ref().map(|value| named_locals(value, locals)).unwrap_or_default();
            collect_pattern_ids(pattern, locals, &mut named);
            named
        }
        Stmt::Expr(expr) => named_locals(expr, locals),
        Stmt::Item(_) => HashSet::new(),
    }
}
