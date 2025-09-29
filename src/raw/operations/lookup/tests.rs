use alloc::{boxed::Box, string::String};

use crate::{
    raw::{
        search_unchecked, InnerNode16, InnerNode2, InnerNode32, InnerNode5, InnerNode64,
        InnerNodeCommon, InnerNodeDirect, LeafNode, NodePtr, OpaqueNodePtr,
    },
    testing::{generate_key_with_prefix, swap, PrefixExpansion},
    TreeMap,
};

#[test]
fn lookup_on_non_copy_leaf() {
    let mut l1: LeafNode<Box<[u8]>, String, 16> =
        LeafNode::with_no_siblings(Box::from([1, 2, 3]), "Hello world my name is".into());
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 4]), "geregog".into());

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, String, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();

    let mut inner_node = InnerNode2::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    inner_node.write_child(3, l1_ptr);
    inner_node.write_child(4, l2_ptr);

    let root = NodePtr::from(&mut inner_node).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l1` and `l2` nodes which they are derived from.
    unsafe {
        let l1_search = search_unchecked(root, [1, 2, 3].as_ref()).unwrap();
        let l2_search = search_unchecked(root, [1, 2, 4].as_ref()).unwrap();

        assert_eq!(l1_search.read().value_ref(), "Hello world my name is");
        assert_eq!(l2_search.read().value_ref(), "geregog");
    }
}

#[test]
fn lookup_on_leaf() {
    let mut leaf = LeafNode::with_no_siblings(Box::from([1, 2, 3]), 123);
    let leaf_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut leaf).to_opaque();

    // SAFETY: The type parameter (`i32`) matches the type that the leaf was
    // constructed with.
    unsafe {
        assert_eq!(
            search_unchecked(leaf_ptr, [1, 2, 3].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123
        );
        assert!(search_unchecked(leaf_ptr, [0, 0, 0].as_ref()).is_none())
    }
}

#[test]
fn lookup_on_full_node2() {
    let mut l1 = LeafNode::with_no_siblings(Box::from([1, 2, 1]), 121);
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 2]), 122);

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();

    let mut inner_node = InnerNode2::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    inner_node.write_child(1, l1_ptr);
    inner_node.write_child(2, l2_ptr);

    let root = NodePtr::from(&mut inner_node).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l_` nodes which they are derived from.
    unsafe {
        assert_eq!(
            search_unchecked(root, [1, 2, 1].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &121
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 2].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &122
        );

        assert!(search_unchecked(root, [].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 10].as_ref()).is_none());
        assert!(search_unchecked(root, [0, 2, 1].as_ref()).is_none());
    }
}

#[test]
fn lookup_on_empty_nodes() {
    let mut n2 = InnerNode2::<Box<[u8]>, (), 16>::empty();
    let mut n5 = InnerNode5::<Box<[u8]>, (), 16>::empty();
    let mut n16 = InnerNode16::empty();
    let mut n32 = InnerNode32::empty();
    let mut n64 = InnerNode64::empty();
    let mut n256 = InnerNodeDirect::empty();

    let roots = vec![
        NodePtr::from(&mut n2).to_opaque(),
        NodePtr::from(&mut n5).to_opaque(),
        NodePtr::from(&mut n16).to_opaque(),
        NodePtr::from(&mut n32).to_opaque(),
        NodePtr::from(&mut n64).to_opaque(),
        NodePtr::from(&mut n256).to_opaque(),
    ];

    for root in roots {
        // SAFETY: All the `search` calls are safe because there are no leaves in this
        // tree.
        unsafe {
            assert!(search_unchecked(root, [1, 2, 1].as_ref()).is_none());
            assert!(search_unchecked(root, [1, 2, 2].as_ref()).is_none());
            assert!(search_unchecked(root, [1, 2, 3].as_ref()).is_none());
            assert!(search_unchecked(root, [1, 2, 4].as_ref()).is_none());
            assert!(search_unchecked(root, [].as_ref()).is_none());
            assert!(search_unchecked(root, [1, 2].as_ref()).is_none());
            assert!(search_unchecked(root, [1, 2, 10].as_ref()).is_none());
            assert!(search_unchecked(root, [0, 2, 1].as_ref()).is_none());
        }
    }
}

#[test]
fn lookup_on_node16() {
    let mut l1 = LeafNode::with_no_siblings(Box::from([1, 2, 1]), 121);
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 2]), 122);
    let mut l3 = LeafNode::with_no_siblings(Box::from([1, 2, 3]), 123);
    let mut l4 = LeafNode::with_no_siblings(Box::from([1, 2, 4]), 124);

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();
    let l3_ptr = NodePtr::from(&mut l3).to_opaque();
    let l4_ptr = NodePtr::from(&mut l4).to_opaque();

    let mut inner_node = InnerNode16::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    inner_node.write_child(1, l1_ptr);
    inner_node.write_child(2, l2_ptr);
    inner_node.write_child(3, l3_ptr);
    inner_node.write_child(4, l4_ptr);

    let root = NodePtr::from(&mut inner_node).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l_` nodes which they are derived from.
    unsafe {
        assert_eq!(
            search_unchecked(root, [1, 2, 1].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &121
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 2].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &122
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 3].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124
        );

        assert!(search_unchecked(root, [].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 10].as_ref()).is_none());
        assert!(search_unchecked(root, [0, 2, 1].as_ref()).is_none());
    }
}

#[test]
fn lookup_on_node32() {
    let mut l1 = LeafNode::with_no_siblings(Box::from([1, 2, 1]), 121);
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 2]), 122);
    let mut l3 = LeafNode::with_no_siblings(Box::from([1, 2, 3]), 123);
    let mut l4 = LeafNode::with_no_siblings(Box::from([1, 2, 4]), 124);

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();
    let l3_ptr = NodePtr::from(&mut l3).to_opaque();
    let l4_ptr = NodePtr::from(&mut l4).to_opaque();

    let mut inner_node = InnerNode32::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    inner_node.write_child(1, l1_ptr);
    inner_node.write_child(2, l2_ptr);
    inner_node.write_child(3, l3_ptr);
    inner_node.write_child(4, l4_ptr);

    let root = NodePtr::from(&mut inner_node).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l_` nodes which they are derived from.
    unsafe {
        assert_eq!(
            search_unchecked(root, [1, 2, 1].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &121
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 2].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &122
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 3].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124
        );

        assert!(search_unchecked(root, [].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 10].as_ref()).is_none());
        assert!(search_unchecked(root, [0, 2, 1].as_ref()).is_none());
    }
}

#[test]
fn lookup_on_node256() {
    let mut l1 = LeafNode::with_no_siblings(Box::from([1u8, 2, 1]), 121);
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 2]), 122);
    let mut l3 = LeafNode::with_no_siblings(Box::from([1, 2, 3]), 123);
    let mut l4 = LeafNode::with_no_siblings(Box::from([1, 2, 4]), 124);

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();
    let l3_ptr = NodePtr::from(&mut l3).to_opaque();
    let l4_ptr = NodePtr::from(&mut l4).to_opaque();

    let mut inner_node = InnerNodeDirect::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    inner_node.write_child(1, l1_ptr);
    inner_node.write_child(2, l2_ptr);
    inner_node.write_child(3, l3_ptr);
    inner_node.write_child(4, l4_ptr);

    let root = NodePtr::from(&mut inner_node).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l_` nodes which they are derived from.
    unsafe {
        assert_eq!(
            search_unchecked(root, [1, 2, 1].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &121
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 2].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &122
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 3].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124
        );

        assert!(search_unchecked(root, [].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 10].as_ref()).is_none());
        assert!(search_unchecked(root, [0, 2, 1].as_ref()).is_none());
    }
}

#[test]
fn lookup_on_n5_n2_layer_tree() {
    // ┌──────────┬────────┐     ┌──────────┬────────┐     ┌───────┬──────────────┐
    // │  Prefix  │  1,2   │  ┌─▶│  Prefix  │  5,6   │  ┌─▶│ Type  │     leaf     │
    // ├──────────┼────────┤  │  ├──────────┼────────┤  │  ├───────┼──────────────┤
    // │   Type   │  n5    │  │  │   Type   │   n2   │  │  │  Key  │ 1,2,3,5,6,1  │
    // ├──────────┼────────┤  │  ├──────────┼────────┤  │  ├───────┼──────────────┤
    // │          │   3    │──┘  │          │   1    │──┘  │ Value │    123561    │
    // │ Children ├────────┤     │ Children ├────────┤     └───────┴──────────────┘
    // │          │   4    │──┐  │          │   2    │──┐  ┌───────┬──────────────┐
    // └──────────┴────────┘  │  └──────────┴────────┘  └─▶│ Type  │     leaf     │
    //                        │  ┌──────────┬────────┐     ├───────┼──────────────┤
    //                        └─▶│  Prefix  │  7,8   │     │  Key  │ 1,2,3,5,6,2  │
    //                           ├──────────┼────────┤     ├───────┼──────────────┤
    //                           │   Type   │   n2   │     │ Value │    124784    │
    //                           ├──────────┼────────┤     └───────┴──────────────┘
    //                           │          │   3    │──┐  ┌───────┬──────────────┐
    //                           │ Children ├────────┤  └─▶│ Type  │     leaf     │
    //                           │          │   4    │──┐  ├───────┼──────────────┤
    //                           └──────────┴────────┘  │  │  Key  │ 1,2,4,7,8,3  │
    //                                                  │  ├───────┼──────────────┤
    //                                                  │  │ Value │    124783    │
    //                                                  │  └───────┴──────────────┘
    //                                                  │  ┌───────┬──────────────┐
    //                                                  └─▶│ Type  │     leaf     │
    //                                                     ├───────┼──────────────┤
    //                                                     │  Key  │ 1,2,4,7,8,4  │
    //                                                     ├───────┼──────────────┤
    //                                                     │ Value │    124784    │
    //                                                     └───────┴──────────────┘

    let mut l1 = LeafNode::with_no_siblings(Box::from([1, 2, 3, 5, 6, 1]), 123561);
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 3, 5, 6, 2]), 123562);
    let mut l3 = LeafNode::with_no_siblings(Box::from([1, 2, 4, 7, 8, 3]), 124783);
    let mut l4 = LeafNode::with_no_siblings(Box::from([1, 2, 4, 7, 8, 4]), 124784);

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();
    let l3_ptr = NodePtr::from(&mut l3).to_opaque();
    let l4_ptr = NodePtr::from(&mut l4).to_opaque();

    let mut n2_left = InnerNode2::from_prefix(&[5, 6], 2);
    let mut n2_right = InnerNode2::from_prefix(&[7, 8], 2);
    let mut n5 = InnerNode5::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    n2_left.write_child(1, l1_ptr);
    n2_left.write_child(2, l2_ptr);

    n2_right.write_child(3, l3_ptr);
    n2_right.write_child(4, l4_ptr);

    let n2_left_ptr = NodePtr::from(&mut n2_left).to_opaque();
    let n2_right_ptr = NodePtr::from(&mut n2_right).to_opaque();

    n5.write_child(3, n2_left_ptr);
    n5.write_child(4, n2_right_ptr);

    let root = NodePtr::from(&mut n5).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l_` nodes which they are derived from.
    unsafe {
        assert_eq!(
            search_unchecked(root, [1, 2, 3, 5, 6, 1].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123561
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 3, 5, 6, 2].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123562
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4, 7, 8, 3].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124783
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4, 7, 8, 4].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124784
        );

        assert!(search_unchecked(root, [1, 2, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 3, 5, 6].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 7, 8].as_ref()).is_none());

        assert!(search_unchecked(root, [1, 2, 3, 50, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 70, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 30, 5, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 40, 7, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [10, 2, 3, 5, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 20, 4, 7, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 3, 5, 60, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 7, 80, 3].as_ref()).is_none());
    }
}

#[test]
fn lookup_on_n32_n2_layer_tree() {
    let mut l1 = LeafNode::with_no_siblings(Box::from([1, 2, 3, 5, 6, 1]), 123561);
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 3, 5, 6, 2]), 123562);
    let mut l3 = LeafNode::with_no_siblings(Box::from([1, 2, 4, 7, 8, 3]), 124783);
    let mut l4 = LeafNode::with_no_siblings(Box::from([1, 2, 4, 7, 8, 4]), 124784);

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();
    let l3_ptr = NodePtr::from(&mut l3).to_opaque();
    let l4_ptr = NodePtr::from(&mut l4).to_opaque();

    let mut n2_left = InnerNode2::from_prefix(&[5, 6], 2);
    let mut n2_right = InnerNode2::from_prefix(&[7, 8], 2);
    let mut n32 = InnerNode2::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    n2_left.write_child(1, l1_ptr);
    n2_left.write_child(2, l2_ptr);

    n2_right.write_child(3, l3_ptr);
    n2_right.write_child(4, l4_ptr);

    let n2_left_ptr = NodePtr::from(&mut n2_left).to_opaque();
    let n2_right_ptr = NodePtr::from(&mut n2_right).to_opaque();

    n32.write_child(3, n2_left_ptr);
    n32.write_child(4, n2_right_ptr);

    let root = NodePtr::from(&mut n32).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l_` nodes which they are derived from.
    unsafe {
        assert_eq!(
            search_unchecked(root, [1, 2, 3, 5, 6, 1].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123561
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 3, 5, 6, 2].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123562
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4, 7, 8, 3].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124783
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4, 7, 8, 4].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124784
        );

        assert!(search_unchecked(root, [1, 2, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 3, 5, 6].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 7, 8].as_ref()).is_none());

        assert!(search_unchecked(root, [1, 2, 3, 50, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 70, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 30, 5, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 40, 7, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [10, 2, 3, 5, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 20, 4, 7, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 3, 5, 60, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 7, 80, 3].as_ref()).is_none());
    }
}

#[test]
fn lookup_on_n256_n2_layer_tree() {
    let mut l1 = LeafNode::with_no_siblings(Box::from([1, 2, 3, 5, 6, 1]), 123561);
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 3, 5, 6, 2]), 123562);
    let mut l3 = LeafNode::with_no_siblings(Box::from([1, 2, 4, 7, 8, 3]), 124783);
    let mut l4 = LeafNode::with_no_siblings(Box::from([1, 2, 4, 7, 8, 4]), 124784);

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();
    let l3_ptr = NodePtr::from(&mut l3).to_opaque();
    let l4_ptr = NodePtr::from(&mut l4).to_opaque();

    let mut n2_left = InnerNode2::from_prefix(&[5, 6], 2);
    let mut n2_right = InnerNode2::from_prefix(&[7, 8], 2);
    let mut n256 = InnerNodeDirect::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    n2_left.write_child(1, l1_ptr);
    n2_left.write_child(2, l2_ptr);

    n2_right.write_child(3, l3_ptr);
    n2_right.write_child(4, l4_ptr);

    let n2_left_ptr = NodePtr::from(&mut n2_left).to_opaque();
    let n2_right_ptr = NodePtr::from(&mut n2_right).to_opaque();

    n256.write_child(3, n2_left_ptr);
    n256.write_child(4, n2_right_ptr);

    let root = NodePtr::from(&mut n256).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l_` nodes which they are derived from.
    unsafe {
        assert_eq!(
            search_unchecked(root, [1, 2, 3, 5, 6, 1].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123561
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 3, 5, 6, 2].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123562
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4, 7, 8, 3].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124783
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4, 7, 8, 4].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124784
        );

        assert!(search_unchecked(root, [1, 2, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 3, 5, 6].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 7, 8].as_ref()).is_none());

        assert!(search_unchecked(root, [1, 2, 3, 50, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 70, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 30, 5, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 40, 7, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [10, 2, 3, 5, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 20, 4, 7, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 3, 5, 60, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 7, 80, 3].as_ref()).is_none());
    }
}

#[test]
fn lookup_on_n2_n2_layer_tree() {
    let mut l1 = LeafNode::with_no_siblings(Box::from([1, 2, 3, 5, 6, 1]), 123561);
    let mut l2 = LeafNode::with_no_siblings(Box::from([1, 2, 3, 5, 6, 2]), 123562);
    let mut l3 = LeafNode::with_no_siblings(Box::from([1, 2, 4, 7, 8, 3]), 124783);
    let mut l4 = LeafNode::with_no_siblings(Box::from([1, 2, 4, 7, 8, 4]), 124784);

    let l1_ptr: OpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::from(&mut l1).to_opaque();
    let l2_ptr = NodePtr::from(&mut l2).to_opaque();
    let l3_ptr = NodePtr::from(&mut l3).to_opaque();
    let l4_ptr = NodePtr::from(&mut l4).to_opaque();

    let mut n2_left = InnerNode2::from_prefix(&[5, 6], 2);
    let mut n2_right = InnerNode2::from_prefix(&[7, 8], 2);
    let mut n2 = InnerNode2::from_prefix(&[1, 2], 2);

    // Update inner node prefix and child slots
    n2_left.write_child(1, l1_ptr);
    n2_left.write_child(2, l2_ptr);

    n2_right.write_child(3, l3_ptr);
    n2_right.write_child(4, l4_ptr);

    let n2_left_ptr = NodePtr::from(&mut n2_left).to_opaque();
    let n2_right_ptr = NodePtr::from(&mut n2_right).to_opaque();

    n2.write_child(3, n2_left_ptr);
    n2.write_child(4, n2_right_ptr);

    let root = NodePtr::from(&mut n2).to_opaque();

    // SAFETY: The references returned from the `search` function only live for the
    // scope of this `unsafe` block, which is shorter that the lifetime of the
    // `l_` nodes which they are derived from.
    unsafe {
        assert_eq!(
            search_unchecked(root, [1, 2, 3, 5, 6, 1].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123561
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 3, 5, 6, 2].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &123562
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4, 7, 8, 3].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124783
        );
        assert_eq!(
            search_unchecked(root, [1, 2, 4, 7, 8, 4].as_ref())
                .unwrap()
                .read()
                .value_ref(),
            &124784
        );

        assert!(search_unchecked(root, [1, 2, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 3, 5, 6].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 7, 8].as_ref()).is_none());

        assert!(search_unchecked(root, [1, 2, 3, 50, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 70, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 30, 5, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 40, 7, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [10, 2, 3, 5, 6, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 20, 4, 7, 8, 3].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 3, 5, 60, 1].as_ref()).is_none());
        assert!(search_unchecked(root, [1, 2, 4, 7, 80, 3].as_ref()).is_none());
    }
}

#[test]
fn lookup_on_tree_with_implicit_prefix_bytes() {
    let mut tree = TreeMap::<_, _, 0>::with_prefix_len();

    for (key, value) in generate_key_with_prefix(
        [3, 3, 3],
        [PrefixExpansion {
            base_index: 0,
            expanded_length: 4,
        }],
    )
    .enumerate()
    .map(swap)
    {
        let _ = tree.try_insert(key, value).unwrap();
    }

    assert_eq!(tree.get([0u8, 0, 0, 0, 0, 0].as_slice()), Some(&0));
    assert_eq!(tree.get([0u8, 0, 0, 0, 0, 1].as_slice()), Some(&1));
    assert_eq!(tree.get([0u8, 0, 0, 0, 0, 4].as_slice()), None);
    assert_eq!(tree.get([4u8, 4, 4, 0, 0, 0].as_slice()), None);

    // This one should end in the middle of a prefix
    assert_eq!(tree.get([0u8, 0].as_slice()), None);
}
