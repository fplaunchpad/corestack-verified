(* What the programs return, in the words of the second statements. Each function here calls one program and says of its
   answer what the laws say. So the laws are about the programs, whatever contract these have of their own. The further
   arguments are any fault, any year, any pixel: what is said holds for all of them.

   Nothing else calls these functions. *)
open Two_codes

let (trees @ total) (s : space) (p : plot) (w : fault) :
    {o : figure option | match o with Some f -> Trees.on_pixels p f && not (is_fault p w) | None -> not (good p)} =
  let o = Trees.trees s p in
  ghost_ (match o with Some f -> Trees.accepted_says p f w | None -> let _ = Trees.refused_says p in Trees.is_trees_def p None); o

let (single @ total) (s : space) (p : plot) (w : fault) :
    {o : figure option | match o with Some f -> Single.on_pixels p f && not (is_fault p w) | None -> not (good p)} =
  let o = Single.single s p in
  ghost_ (match o with Some f -> Single.accepted_says p f w | None -> let _ = Single.refused_says p in Single.is_single_def p None); o

let (sown_percent @ total) (s : space) (i : Sown_percent.input) (m : int) (t : Sown_percent.trouble) :
    {a : Sown_percent.answer | Sown_percent.on_maps i a m && (match a with Refused -> not (Sown_percent.accepted i) | _ -> not (Sown_percent.is_trouble i t))} =
  let a = Sown_percent.sown_percent s i in
  ghost_ (Sown_percent.says i a m; Sown_percent.defined_def i a; match a with Refused -> () | _ -> Sown_percent.accepted_says i a t); a

let (of_label @ total) (runs : bool) (label : int) (soil : int) :
    {a : Curve_number.answer | Curve_number.says (Curve_number.ground_of_label label) runs soil a} =
  let a = Curve_number.of_label runs label soil in ghost_ (Curve_number.label_says runs label soil a); a

let (of_land @ total) (runs : bool) (kind : int) (season : int) (soil : int) :
    {a : Curve_number.answer | Curve_number.land_says_that runs kind season soil a} =
  let a = Curve_number.of_land runs kind season soil in ghost_ (Curve_number.land_says runs kind season soil a); a

(* The row of numbers, and the answer behind the one of unit [i]. Outside the row the answer says nothing. *)
type row = { numbers : int iarray option; behind : Curve_number.answer }

let (units @ total) (l : Join_spec.terrain) (s : int) (i : int) :
    {o : row | match o.numbers with
      | None -> s < 0 || 2 < s || Iarray.length l.soil <> Iarray.length l.kind
      | Some r -> 0 <= s && s <= 2 && Iarray.length l.soil = Iarray.length l.kind && Iarray.length r = Iarray.length l.kind
        && (i < 0 || Iarray.length l.kind <= i
            || (Curve_number.land_says_that l.water_runs_off (Values.item l.kind i) s (Values.item l.soil i) o.behind
                && (match o.behind with
                    | Number n -> Values.item r i = n && 1 <= n && n <= 100
                    | Holds_all -> Values.item r i = 0
                    | No_season -> false
                    | _ -> Values.item r i = -1)))} =
  let numbers = Curve_number.units l s in
  ghost_ (Curve_number.no_units l s numbers);
  match numbers with
  | Some r when 0 <= i && i < Iarray.length l.kind -> let behind = Curve_number.unit_says l s r i in { numbers; behind }
  | _ -> { numbers; behind = No_season }

module Density_of = struct
  open Forest
  let (density @ total) (z : {z : Risk_spec.column | Iarray.length z = 200_000}) (m : Risk_spec.input) (f : Density.fault) (i : int) :
      {a : Density.answer | match a with
        | Bad_maps -> not (Risk_spec.valid m)
        | No_classes -> not (Density.is_fault m f)
          && (i < 0 || Risk_spec.size m <= i || not (Values.item m.inside i = 1 && Values.item m.s1 i = 1 && Values.item m.s3 i = 0))
        | Densities b -> not (Density.is_fault m f) && Density.threshold_is m b.threshold && Density.defined m a} =
    let a = Density.density z m in
    ghost_ (Density.defined_def m a;
      match a with
      | Bad_maps -> let _ = Density.refused_says m in ()
      | No_classes -> Risk_spec.valid_def m; if 0 <= i && i < Risk_spec.size m then Density.no_classes_says m f i else Density.no_classes_says m f 0
      | Densities b -> let _ = Density.accepted_says m b f in Density.threshold_says m b); a
end

module Distance_of = struct
  open Plant
  (* The answer, and a pixel [(column, line)] at the distance that the pixel [(x, y)] has. Where there is no distance, it
     says nothing. *)
  type 'maps found = { maps : 'maps option; column : int; line : int }

  let (to_target @ total) (i : To_target.input) (f : To_target.fault) (y : int) (x : int) (b : int) (a : int) :
      {o : To_target.maps found | match o.maps with
        | None -> not (To_target.accepted i)
        | Some r -> not (To_target.is_fault i f) && To_target.measured i r
          && (let inside (y : int) (x : int) = 0 <= y && y < Iarray.length i.values && 0 <= x && x < Distances.columns_in i.values in
              let d = Spec.cell r.distances x y in
              not (inside y x)
              || (Spec.cell r.mask x y = (if To_target.is_target i x y then 1 else 0) && -1 <= d
                  && (d = -1 || (inside o.line o.column && To_target.is_target i o.column o.line
                                 && (let far = To_target.Length.span i.side x y o.column o.line in To_target.Length.at_least d far && To_target.Length.less_than_one_more d far)))
                  && (not (inside b a && To_target.is_target i a b) || (0 <= d && To_target.Length.at_least d (To_target.Length.span i.side x y a b)))))} =
    let o = To_target.to_target i in
    ghost_ (To_target.right_def i o;
      match o with
      | None -> let _ = To_target.refused_says i in ()
      | Some r ->
        To_target.accepted_says i r f;
        if 0 <= y && y < Iarray.length i.values && 0 <= x && x < Distances.columns_in i.values then begin
          To_target.mask_says i r y x;
          if 0 <= b && b < Iarray.length i.values && 0 <= a && a < Distances.columns_in i.values && To_target.is_target i a b then To_target.nearest i r y x a b else ()
        end else ());
    match o with
    | Some r when 0 <= y && y < Iarray.length i.values && 0 <= x && x < Distances.count_columns i.values && Spec.cell r.distances x y <> -1 ->
      let p = To_target.reached i r y x in { maps = o; column = p.#column; line = p.#line }
    | _ -> { maps = o; column = 0; line = 0 }

  let (to_feature @ total) (i : To_feature.input) (f : To_feature.fault) (y : int) (x : int) (b : int) (a : int) :
      {o : To_feature.maps found | match o.maps with
        | None -> not (To_feature.accepted i)
        | Some r -> not (To_feature.is_fault i f) && To_feature.measured i r
          && (let h : int = To_feature.rows_in i.feature in let w : int = To_feature.columns_of i.feature in
              let d = Spec.cell r.distances x y in
              y < 0 || h <= y || x < 0 || w <= x
              || (-1 <= d
                  && (d = -1 || (0 <= o.line && o.line < h && 0 <= o.column && o.column < w && To_feature.is_feature i.feature o.column o.line
                                 && (let far = To_feature.Length.span i.ground x y o.column o.line in To_feature.Length.at_least d far && To_feature.Length.less_than_one_more d far)))
                  && (b < 0 || h <= b || a < 0 || w <= a || not (To_feature.is_feature i.feature a b)
                      || (0 <= d && To_feature.Length.at_least d (To_feature.Length.span i.ground x y a b)))))} =
    let o = To_feature.to_feature i in
    ghost_ (To_feature.right_def i o;
      match o with
      | None -> let _ = To_feature.refused_says i in ()
      | Some r ->
        To_feature.accepted_says i r f;
        let h = To_feature.rows_in i.feature in let w = To_feature.columns_of i.feature in
        if 0 <= y && y < h && 0 <= x && x < w then begin
          if 0 <= b && b < h && 0 <= a && a < w && To_feature.is_feature i.feature a b then To_feature.nearest i r y x a b else ()
        end else ());
    let #{ To_feature.h; w } = To_feature.shape i.feature in
    match o with
    | Some r when 0 <= y && y < h && 0 <= x && x < w && Spec.cell r.distances x y <> -1 ->
      let p = To_feature.reached i r y x in { maps = o; column = p.#column; line = p.#line }
    | _ -> { maps = o; column = 0; line = 0 }
end

module Index_of = struct
  open Relief
  let (position_index @ total) (r : Landforms.rule) (m : Landforms.land_maps) (a : {a : Landforms.answer | Landforms.from_right r m a})
      (f : Position_index.fault) (large : bool) (y : int) (x : int) :
      {o : Position_index.result | Position_index.is_result r m o
        && (if Landforms.surveyed m then
              not (Position_index.is_fault m f)
              && (let s = Position_index.sums_at large o in
                  let t = Landforms_spec.at (Position_index.positions_at large o) y x in
                  let q = Landforms_spec.at (Position_index.indexes_at large o) y x in
                  if t = -1_000_000_000_000 || Bigint.( <= ) (Bigint.mul s.n s.squares) (Bigint.mul s.sum s.sum) then q = -1_000_000_000_000
                  else Position_index.Squared.says s.n s.sum s.squares t q)
            else Iarray.length o.small = 0 && Iarray.length o.large = 0)} =
    let o = Position_index.position_index r m a in
    ghost_ (Position_index.is_result_def r m o; (match Position_index.result_says r m o f with Refused _ -> () | Answered -> ());
      if Landforms.surveyed m then begin
        Position_index.pixel_index r m o large y x;
        let s = Position_index.sums_at large o in
        let t = Landforms_spec.at (Position_index.positions_at large o) y x in
        let q = Landforms_spec.at (Position_index.indexes_at large o) y x in
        Position_index.none_says s t q; Landforms_spec.spread_def s; Landforms_spec.Exact.spread_def s.n s.sum s.squares;
        if t <> -1_000_000_000_000 && Bigint.( < ) 0Z (Landforms_spec.spread s) then Position_index.squares_say s t q else ()
      end else ()); o
end
