//! Results about syntax nodes, as arrays indexed by the nodes' numbers.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

use crate::{Definition, NodeId};

/// Something with a number in the syntax tree of its definition. One made
/// outside of the parser has none until it is part of a definition.
pub trait Node {
    fn node(&self) -> Option<NodeId>;
}

impl Node for NodeId {
    fn node(&self) -> Option<NodeId> {
        Some(*self)
    }
}

impl Node for Option<NodeId> {
    fn node(&self) -> Option<NodeId> {
        *self
    }
}

impl Node for crate::Span {
    fn node(&self) -> Option<NodeId> {
        let is_numbered = self.node != crate::UNNUMBERED;
        is_numbered.then_some(NodeId { definition: self.node_definition, index: self.node })
    }
}

impl<T: Node + ?Sized> Node for &T {
    fn node(&self) -> Option<NodeId> {
        (**self).node()
    }
}

impl<T: Node + ?Sized> Node for Box<T> {
    fn node(&self) -> Option<NodeId> {
        (**self).node()
    }
}

/// Definitions are small numbers of our own, and this is read for every node.
#[derive(Default)]
struct DefinitionHasher(u64);

impl Hasher for DefinitionHasher {
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|byte| self.write_u32(u32::from(*byte)));
    }

    fn write_u32(&mut self, value: u32) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(value)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }

    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

/// A value for some of the nodes of some definitions: an array for each
/// definition, indexed by the node's number.
#[derive(Clone, Debug, PartialEq)]
pub struct NodeMap<V> {
    definitions: HashMap<Definition, Vec<Option<V>>, BuildHasherDefault<DefinitionHasher>>,
}

impl<V> Default for NodeMap<V> {
    fn default() -> Self {
        Self { definitions: HashMap::default() }
    }
}

impl<V> NodeMap<V> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get(&self, node: impl Node) -> Option<&V> {
        let node = node.node()?;
        self.definitions.get(&node.definition)?.get(node.index as usize)?.as_ref()
    }

    pub fn get_mut(&mut self, node: impl Node) -> Option<&mut V> {
        let node = node.node()?;
        self.definitions.get_mut(&node.definition)?.get_mut(node.index as usize)?.as_mut()
    }

    pub fn contains_key(&self, node: impl Node) -> bool {
        self.get(node).is_some()
    }

    /// # Panics
    /// If `node` has no number, because nothing could read the value back.
    pub fn insert(&mut self, node: impl Node, value: V) -> Option<V> {
        self.slot(node.node().expect("a node with a result has a number")).replace(value)
    }

    pub fn remove(&mut self, node: impl Node) -> Option<V> {
        let node = node.node()?;
        self.definitions.get_mut(&node.definition)?.get_mut(node.index as usize)?.take()
    }

    /// The value of `node`, which is `make()` if it has none.
    ///
    /// # Panics
    /// As [`NodeMap::insert`].
    pub fn get_or_insert_with(&mut self, node: impl Node, make: impl FnOnce() -> V) -> &mut V {
        self.slot(node.node().expect("a node with a result has a number")).get_or_insert_with(make)
    }

    fn slot(&mut self, node: NodeId) -> &mut Option<V> {
        let nodes = self.definitions.entry(node.definition).or_default();
        let index = node.index as usize;
        if nodes.len() <= index {
            nodes.resize_with(index + 1, || None);
        }
        &mut nodes[index]
    }

    pub fn is_empty(&self) -> bool {
        self.iter().next().is_none()
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.definitions.values_mut().flatten().flatten()
    }

    /// Every node with a value, the nodes of a definition in source order.
    pub fn iter(&self) -> impl Iterator<Item = (NodeId, &V)> {
        self.definitions.iter().flat_map(|(definition, nodes)| {
            nodes.iter().enumerate().filter_map(|(index, value)| {
                Some((NodeId { definition: *definition, index: index as u32 }, value.as_ref()?))
            })
        })
    }
}

/// Some of the nodes of some definitions.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct NodeSet(NodeMap<()>);

impl NodeSet {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn contains(&self, node: impl Node) -> bool {
        self.0.contains_key(node)
    }

    /// # Panics
    /// As [`NodeMap::insert`].
    pub fn insert(&mut self, node: impl Node) {
        self.0.insert(node, ());
    }
}
