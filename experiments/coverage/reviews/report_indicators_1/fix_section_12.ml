(* For build.sh, behind section_11: sections 2 and 12 keep to section 2 of the rule, each cell with its own reason. *)
let (section_2 @ total) (a : Bigint.t) (b : Bigint.t) (ys : Bigint.t list) (w : Bigint.t) (c : Cell_spec.cell) (two : Cell_spec.cell list) :
    {u : unit | match Rule_spec.figures 2Z a b ys w [ c ] two with [ _; reason ] -> reason === c.Cell_spec.why | _ -> false} =
  Rule_spec.figures_def 2Z a b ys w [ c ] two; Cell_spec.at_def [ c ] 0Z; Rule_spec.put_def (Rule_spec.alone c) []; Figure_laws.alone_is c
let (section_12 @ total) (c : Cell_spec.cell) :
    {u : unit | match Rule_spec.weeks [ c ] with
      | [ _; r0; _; r1; _; r2; _; r3; _; r4 ] ->
        let why = if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else (match Cell_spec.entries c with [] -> 5Z | _ -> 0Z) in r0 === why && r1 === why && r2 === why && r3 === why && r4 === why
      | _ -> false} =
  let l = Cell_spec.entries c in let season = (match l with [] -> false | _ -> true) in
  Rule_spec.weeks_def [ c ]; Cell_spec.at_def [ c ] 0Z; Cell_spec.first_missing_def [ c ]; Cell_spec.first_missing_def []; Cell_spec.none_def c.Cell_spec.why; Cell_spec.none_def 5Z;
  let f (v : Bigint.t) : {f : Cell_spec.figure | f === Cell_spec.figure_if [ c ] season v} = Cell_spec.figure_if [ c ] season v in
  let one (v : Bigint.t) : {u : unit | (f v).Cell_spec.reason === (if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else if season then 0Z else 5Z)} = Cell_spec.figure_if_def [ c ] season v; Cell_spec.known_def v; ignore (f v : Cell_spec.figure) in
  let v0 = Rule_spec.labels 0Z l in let v1 = Rule_spec.labels 1Z l in let v2 = Rule_spec.labels 2Z l in let v3 = Rule_spec.labels 3Z l in let v4 = Rule_spec.other_labels l in
  one v0; one v1; one v2; one v3; one v4;
  let p4 = Rule_spec.put (f v4) [] in let p3 = Rule_spec.put (f v3) p4 in let p2 = Rule_spec.put (f v2) p3 in let p1 = Rule_spec.put (f v1) p2 in
  Rule_spec.put_def (f v4) []; Rule_spec.put_def (f v3) p4; Rule_spec.put_def (f v2) p3; Rule_spec.put_def (f v1) p2; Rule_spec.put_def (f v0) p1
