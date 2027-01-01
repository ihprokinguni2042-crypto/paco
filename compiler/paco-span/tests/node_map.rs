use paco_span::{Definition, FileId, NodeId, NodeMap, NodeSet};

fn node(definition: u32, index: u32) -> NodeId {
    NodeId { definition: Definition::new(FileId::ROOT, definition), index }
}

#[test]
fn a_node_map_keeps_the_nodes_of_each_definition_apart() {
    let mut map = NodeMap::new();
    assert_eq!(map.insert(node(1, 3), "a"), None);
    assert_eq!(map.insert(node(2, 3), "b"), None);
    assert_eq!(map.insert(node(1, 3), "c"), Some("a"));
    assert_eq!((map.get(node(1, 3)), map.get(node(2, 3))), (Some(&"c"), Some(&"b")));
    assert_eq!((map.get(node(1, 0)), map.get(node(1, 9)), map.get(None)), (None, None, None));
    assert_eq!(map.remove(node(1, 3)), Some("c"));
    assert!(!map.contains_key(node(1, 3)) && !map.is_empty());
}

#[test]
fn a_node_map_makes_a_missing_value_once() {
    let mut map = NodeMap::new();
    *map.get_or_insert_with(node(1, 2), || 1) += 1;
    assert_eq!(*map.get_or_insert_with(node(1, 2), || 7), 2);
}

#[test]
fn a_node_set_has_what_was_inserted() {
    let mut set = NodeSet::new();
    set.insert(node(1, 2));
    assert!(set.contains(node(1, 2)) && !set.contains(node(1, 1)) && !set.contains(None));
}

#[test]
#[should_panic]
fn a_result_about_a_node_without_a_number_is_a_bug() {
    NodeMap::new().insert(None, 1);
}
