(* The areas of wide_spec.ml, sooner: with the fractions of quick_area.ml in native/shape_chains. All else is the text of the definition, and each result is equal to that of it. *)
open Bigint
open Area_spec
open Wide_spec
open Quick_area

let rec (quick_band @ total) (rounds : t) (polygon : edge list) (sheets : edge list list) (west : t) (east : t) (low : t) (high : t) : {r : fraction | r === band rounds polygon sheets west east low high} =
  ghost_ (band_def rounds polygon sheets west east low high);
  let polygon = within low high polygon in
  let sheets = sheets_left sheets west east low high in
  match sheets with
  | [] -> zero ()
  | _ :: _ ->
    if some_full sheets east low high then quick_strip true polygon low high
    else
      let all = edges_put polygon (sheet_edges (0Z - 1Z) sheets) in
      if 0Z < rounds && low + 1Z < high && more_than 24Z all && halves_help low high all then
        let middle = (low + high) / 2Z in
        let a = quick_band (rounds - 1Z) polygon sheets west east low middle in let b = quick_band (rounds - 1Z) polygon sheets west east middle high in quick_reduced (plus a b)
      else quick_strip false all low high
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (quick_bands @ total) (u : t) (polygon : edge list) (sheets : edge list list) (west : t) (east : t) (south : t) (north : t) (j : t) (low : t) :
    {r : fraction list | r === bands u polygon sheets west east south north j low} =
  ghost_ (bands_def u polygon sheets west east south north j low);
  if 0Z < u && low < north then
    let f = times (cell Steps j) (quick_band 60Z polygon sheets west east (most low south) (least (low + u) north)) in f :: quick_bands u polygon sheets west east south north (j + 1Z) (low + u)
  else []
[@@decreases if low < north then north - low else 0Z]
let (quick_banded @ total) (u : t) (polygon : edge list) (sheets : edge list list) (b : box) : {r : fraction | r === banded u polygon sheets b} =
  ghost_ (banded_def u polygon sheets b);
  match b with
  | Nothing -> zero ()
  | Box (west, east, south, north) ->
    if south < north then (let f = quick_sum 24Z (quick_bands u polygon sheets west east south north (south / u) (south / u * u)) in ghost_ (in_cm2_def u f); quick_reduced { n = 10Z * f.n; d = f.d * (u * u) })
    else zero ()
let (quick_area_in @ total) (g : widened) (u : t) (polygon : corner list list list) : {r : fraction | r === area_in g u polygon} =
  ghost_ (area_in_def g u polygon);
  let b = shape_box polygon Nothing in let its = edges 0Z 1Z polygon [] in let outline = wings_near b g.wings in
  let first = quick_banded u its outline b in
  match pieces_near b g.round_it g.hems with
  | [] -> first
  | h :: more -> if at_most (quick_area Steps u polygon) first then first else quick_banded u its (sheets_put outline (h :: more)) b
