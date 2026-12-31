(* The results with nothing but functions as premises: each condition stands in the statement, for each list of which it is asked. only_one.ml of build.sh has the same statements. *)
open Bigint
open In_shapes
open Shape_spec
open Edge_spec
open Edge_plain
open One_spec
open One_laws

(* In each proof the conditions are put into one record, for the laws of one_laws.ml. It is written out each time: the checker gives no value to one that a function makes. *)

(* Two lists that meet the four conditions for one outline have the same edges. *)
let (one_set_told @ total) (fill : fill) (o : outline) (k : arrow list) (l : arrow list)
    (turns_k : ((w : {w : location | not (on_outline o w) && have_point k w = 0Z}) -> {u : unit | turns_at k w = counted_if (is_in_shape fill o w)}) @ total)
    (even_k : ((w : location) -> {u : unit | begin_at k w = end_at k w}) @ total)
    (apart_k : ((w : location) -> (i : t) -> (j : {j : t | i <> j}) -> (a : {a : arrow | edge_at k i === Some a && has_point a w}) -> (b : {b : arrow | edge_at k j === Some b && has_point b w}) ->
      {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}) @ total)
    (long_k : ((w : location) -> (i : t) -> (a : {a : arrow | edge_at k i === Some a}) -> {u : unit | not (begins_at a w && ends_at a w)}) @ total)
    (bent_k : ((w : {w : location | begin_at k w = 1Z && end_at k w = 1Z}) -> (i : t) -> (j : t) -> (a : {a : arrow | edge_at k i === Some a && ends_at a w}) -> (b : {b : arrow | edge_at k j === Some b && begins_at b w}) ->
      {u : unit | not (one_direction a b)}) @ total)
    (turns_l : ((w : {w : location | not (on_outline o w) && have_point l w = 0Z}) -> {u : unit | turns_at l w = counted_if (is_in_shape fill o w)}) @ total)
    (even_l : ((w : location) -> {u : unit | begin_at l w = end_at l w}) @ total)
    (apart_l : ((w : location) -> (i : t) -> (j : {j : t | i <> j}) -> (a : {a : arrow | edge_at l i === Some a && has_point a w}) -> (b : {b : arrow | edge_at l j === Some b && has_point b w}) ->
      {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}) @ total)
    (long_l : ((w : location) -> (i : t) -> (a : {a : arrow | edge_at l i === Some a}) -> {u : unit | not (begins_at a w && ends_at a w)}) @ total)
    (bent_l : ((w : {w : location | begin_at l w = 1Z && end_at l w = 1Z}) -> (i : t) -> (j : t) -> (a : {a : arrow | edge_at l i === Some a && ends_at a w}) -> (b : {b : arrow | edge_at l j === Some b && begins_at b w}) ->
      {u : unit | not (one_direction a b)}) @ total)
    : {u : unit | same_edges k l} =
  let one : meets = { way_ = fill; shape = o; list_ = k; turns_told = (fun w -> turns_k w; ()); begin_and_end = (fun w -> even_k w; ()); two_apart = (fun w i j a b -> apart_k w i j a b; ());
      has_length = (fun w i a -> long_k w i a; ()); bent_ = (fun w i j a b -> bent_k w i j a b; ()) } in
  let two : meets = { way_ = fill; shape = o; list_ = l; turns_told = (fun w -> turns_l w; ()); begin_and_end = (fun w -> even_l w; ()); two_apart = (fun w i j a b -> apart_l w i j a b; ());
      has_length = (fun w i a -> long_l w i a; ()); bent_ = (fun w i j a b -> bent_l w i j a b; ()) } in
  one_set one two
(* In lowest terms and in order they are one list. *)
let (one_list_told @ total) (fill : fill) (o : outline) (k : {k : arrow list | all_lowest k && all_in_order k}) (l : {l : arrow list | all_lowest l && all_in_order l})
    (turns_k : ((w : {w : location | not (on_outline o w) && have_point k w = 0Z}) -> {u : unit | turns_at k w = counted_if (is_in_shape fill o w)}) @ total)
    (even_k : ((w : location) -> {u : unit | begin_at k w = end_at k w}) @ total)
    (apart_k : ((w : location) -> (i : t) -> (j : {j : t | i <> j}) -> (a : {a : arrow | edge_at k i === Some a && has_point a w}) -> (b : {b : arrow | edge_at k j === Some b && has_point b w}) ->
      {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}) @ total)
    (long_k : ((w : location) -> (i : t) -> (a : {a : arrow | edge_at k i === Some a}) -> {u : unit | not (begins_at a w && ends_at a w)}) @ total)
    (bent_k : ((w : {w : location | begin_at k w = 1Z && end_at k w = 1Z}) -> (i : t) -> (j : t) -> (a : {a : arrow | edge_at k i === Some a && ends_at a w}) -> (b : {b : arrow | edge_at k j === Some b && begins_at b w}) ->
      {u : unit | not (one_direction a b)}) @ total)
    (turns_l : ((w : {w : location | not (on_outline o w) && have_point l w = 0Z}) -> {u : unit | turns_at l w = counted_if (is_in_shape fill o w)}) @ total)
    (even_l : ((w : location) -> {u : unit | begin_at l w = end_at l w}) @ total)
    (apart_l : ((w : location) -> (i : t) -> (j : {j : t | i <> j}) -> (a : {a : arrow | edge_at l i === Some a && has_point a w}) -> (b : {b : arrow | edge_at l j === Some b && has_point b w}) ->
      {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}) @ total)
    (long_l : ((w : location) -> (i : t) -> (a : {a : arrow | edge_at l i === Some a}) -> {u : unit | not (begins_at a w && ends_at a w)}) @ total)
    (bent_l : ((w : {w : location | begin_at l w = 1Z && end_at l w = 1Z}) -> (i : t) -> (j : t) -> (a : {a : arrow | edge_at l i === Some a && ends_at a w}) -> (b : {b : arrow | edge_at l j === Some b && begins_at b w}) ->
      {u : unit | not (one_direction a b)}) @ total)
    : {u : unit | k === l} =
  let one : meets = { way_ = fill; shape = o; list_ = k; turns_told = (fun w -> turns_k w; ()); begin_and_end = (fun w -> even_k w; ()); two_apart = (fun w i j a b -> apart_k w i j a b; ());
      has_length = (fun w i a -> long_k w i a; ()); bent_ = (fun w i j a b -> bent_k w i j a b; ()) } in
  let two : meets = { way_ = fill; shape = o; list_ = l; turns_told = (fun w -> turns_l w; ()); begin_and_end = (fun w -> even_l w; ()); two_apart = (fun w i j a b -> apart_l w i j a b; ());
      has_length = (fun w i a -> long_l w i a; ()); bent_ = (fun w i j a b -> bent_l w i j a b; ()) } in
  written_def k; written_def l; one_list one two
(* Such a list has an edge only when the outline has a point inside that is on none of its sides. *)
let (a_point_inside @ total) (fill : fill) (o : outline) (l : {l : arrow list | match l with [] -> false | _ -> true})
    (turns_l : ((w : {w : location | not (on_outline o w) && have_point l w = 0Z}) -> {u : unit | turns_at l w = counted_if (is_in_shape fill o w)}) @ total)
    (even_l : ((w : location) -> {u : unit | begin_at l w = end_at l w}) @ total)
    (apart_l : ((w : location) -> (i : t) -> (j : {j : t | i <> j}) -> (a : {a : arrow | edge_at l i === Some a && has_point a w}) -> (b : {b : arrow | edge_at l j === Some b && has_point b w}) ->
      {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}) @ total)
    (long_l : ((w : location) -> (i : t) -> (a : {a : arrow | edge_at l i === Some a}) -> {u : unit | not (begins_at a w && ends_at a w)}) @ total)
    (bent_l : ((w : {w : location | begin_at l w = 1Z && end_at l w = 1Z}) -> (i : t) -> (j : t) -> (a : {a : arrow | edge_at l i === Some a && ends_at a w}) -> (b : {b : arrow | edge_at l j === Some b && begins_at b w}) ->
      {u : unit | not (one_direction a b)}) @ total)
    : {w : location | not (on_outline o w) && is_in_shape fill o w} =
  let m : meets = { way_ = fill; shape = o; list_ = l; turns_told = (fun w -> turns_l w; ()); begin_and_end = (fun w -> even_l w; ()); two_apart = (fun w i j a b -> apart_l w i j a b; ());
      has_length = (fun w i a -> long_l w i a; ()); bent_ = (fun w i j a b -> bent_l w i j a b; ()) } in
  point_inside m
(* A list that meets the conditions has the edges of the program. In lowest terms and in order it is the list of the program. *)
let (edges_of_the_program @ total) (fill : fill) (o : outline) (l : arrow list)
    (turns_l : ((w : {w : location | not (on_outline o w) && have_point l w = 0Z}) -> {u : unit | turns_at l w = counted_if (is_in_shape fill o w)}) @ total)
    (even_l : ((w : location) -> {u : unit | begin_at l w = end_at l w}) @ total)
    (apart_l : ((w : location) -> (i : t) -> (j : {j : t | i <> j}) -> (a : {a : arrow | edge_at l i === Some a && has_point a w}) -> (b : {b : arrow | edge_at l j === Some b && has_point b w}) ->
      {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}) @ total)
    (long_l : ((w : location) -> (i : t) -> (a : {a : arrow | edge_at l i === Some a}) -> {u : unit | not (begins_at a w && ends_at a w)}) @ total)
    (bent_l : ((w : {w : location | begin_at l w = 1Z && end_at l w = 1Z}) -> (i : t) -> (j : t) -> (a : {a : arrow | edge_at l i === Some a && ends_at a w}) -> (b : {b : arrow | edge_at l j === Some b && begins_at b w}) ->
      {u : unit | not (one_direction a b)}) @ total)
    : {u : unit | same_edges (repaired fill o) l} =
  let m : meets = { way_ = fill; shape = o; list_ = l; turns_told = (fun w -> turns_l w; ()); begin_and_end = (fun w -> even_l w; ()); two_apart = (fun w i j a b -> apart_l w i j a b; ());
      has_length = (fun w i a -> long_l w i a; ()); bent_ = (fun w i j a b -> bent_l w i j a b; ()) } in
  Only_laws.only_these_edges m
let (list_of_the_program @ total) (fill : fill) (o : outline) (l : {l : arrow list | all_lowest l && all_in_order l})
    (turns_l : ((w : {w : location | not (on_outline o w) && have_point l w = 0Z}) -> {u : unit | turns_at l w = counted_if (is_in_shape fill o w)}) @ total)
    (even_l : ((w : location) -> {u : unit | begin_at l w = end_at l w}) @ total)
    (apart_l : ((w : location) -> (i : t) -> (j : {j : t | i <> j}) -> (a : {a : arrow | edge_at l i === Some a && has_point a w}) -> (b : {b : arrow | edge_at l j === Some b && has_point b w}) ->
      {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}) @ total)
    (long_l : ((w : location) -> (i : t) -> (a : {a : arrow | edge_at l i === Some a}) -> {u : unit | not (begins_at a w && ends_at a w)}) @ total)
    (bent_l : ((w : {w : location | begin_at l w = 1Z && end_at l w = 1Z}) -> (i : t) -> (j : t) -> (a : {a : arrow | edge_at l i === Some a && ends_at a w}) -> (b : {b : arrow | edge_at l j === Some b && begins_at b w}) ->
      {u : unit | not (one_direction a b)}) @ total)
    : {u : unit | l === repaired fill o} =
  let m : meets = { way_ = fill; shape = o; list_ = l; turns_told = (fun w -> turns_l w; ()); begin_and_end = (fun w -> even_l w; ()); two_apart = (fun w i j a b -> apart_l w i j a b; ());
      has_length = (fun w i a -> long_l w i a; ()); bent_ = (fun w i j a b -> bent_l w i j a b; ()) } in
  written_def l; Only_laws.only_this_list m
