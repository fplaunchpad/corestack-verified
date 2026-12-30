(* Section 1 of the rule, what stands between the steps. Definition.

   The steps themselves are those of native/watershed_texts: rows_spec.ml has the totals, means and trends, grid_spec.ml the cells of the watersheds and
   marked_spec.ml the conditions. A figure goes from one to the next as the exact fraction that it is there, with its reason. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* [absent] is 1 when a cell without a line is read as 0. Other reasons stay. *)
let[@def] read_as (absent : t) (c : cell) : cell = if absent = 1Z && c.why = 2Z then known 0Z else c
let[@def] rec all_read (absent : t) (l : cell list) : cell list = match l with [] -> [] | c :: rest -> read_as absent c :: all_read absent rest

(* The strict total of some cells, as a cell of the next step. *)
let[@def] whole_of (l : cell list) : cell = as_cell (total_of 0Z (single l))

(* A test: at least [limit], or above it when [above] is 1. *)
let[@def] tested (above : t) (limit : t) (c : cell) : cell = over c.why (one_if (if above = 1Z then limit < num c else limit <= num c))
let[@def] rec all_tested (above : t) (limit : t) (l : cell list) : cell list = match l with [] -> [] | c :: rest -> tested above limit c :: all_tested above limit rest
