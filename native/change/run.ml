(* Areas of change of land cover in each watershed, for the six themes.

   Reads six yearly maps and the polygons, places the pixels, and hands the rows to the
   proved code. Reading, placing and writing are outside the proof. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Printf

let theme (t : int) : Change_spec.theme = if 0 <= t && t <= 5 then t else failwith "theme"

(* Three years in a row, and three later ones in a row. *)
let periods = function
  | [a; b; c; d; e; f] -> b = a + 1 && c = b + 1 && c < d && e = d + 1 && f = e + 1
  | _ -> false

(* The code of every theme for all values 0 to 13 in the six years, one byte each, the last
   year running fastest. For comparison with another program. *)
let codes out =
  Out_channel.with_open_bin out (fun ch ->
    for t = 0 to 5 do
      let t = theme t in
      for k = 0 to 14 * 14 * 14 * 14 * 14 * 14 - 1 do
        let v p = k / p mod 14 in
        output_byte ch (Change_kernel.code_of t true (v 537824) (v 38416) (v 2744) (v 196) (v 14) (v 1))
      done
    done)

let () =
  match Sys.argv with
  | [|_; "codes"; out|] -> codes out
  | [|_; earth; dir; boundaries; shape; years; out|] ->
    let earth = match earth with "sphere" -> Window.sphere | "ellipsoid" -> Window.ellipsoid
      | _ -> failwith "sphere or ellipsoid" in
    let years = List.map (fun y -> if String.length y = 4 && String.for_all (fun c -> '0' <= c && c <= '9') y
      then int_of_string y else failwith "a year has four digits")
      (String.split_on_char ',' years) in
    if List.length years <> 6 then failwith "six years expected, three early and three late";
    if not (periods years) then failwith "each period has three years in a row, and the late one comes after the early one";
    let _, regions = Geo.read boundaries in
    let regions = Shape.read shape regions in
    let maps = List.map (fun y -> Wcs.read (Filename.concat dir (sprintf "%d.tif" y))) years in
    let grid = (List.hd maps).grid in
    if List.exists (fun (m : Raster.t) -> m.grid <> grid) maps then failwith "the grids differ";
    let part = out ^ ".part" in
    Out_channel.with_open_bin part (fun ch ->
      fprintf ch "uid,theme,%sother,missing,total,changed\n"
        (String.concat "" (List.init 9 (fun i -> sprintf "code_%d," (i + 1))));
      List.iter (fun (region : Geo.region) ->
        let zones = List.map (fun m -> Window.zone (Window.window earth m region)) maps in
        match zones with
        | [(a, ground); (b, _); (c, _); (d, _); (e, _); (f, _)] ->
          let y : Change_kernel.years = { a; b; c; d; e; f } in
          for t = 0 to 5 do
            let w = Change_table.areas_of_change (theme t) y ground in
            if not w.ok then failwith (region.uid ^ ": refused, for example because the years do not cover the same pixels");
            let x = w.table in
            fprintf ch "%s,%d%s\n" region.uid t (String.concat "" (List.map (sprintf ",%d")
              [x.c1; x.c2; x.c3; x.c4; x.c5; x.c6; x.c7; x.c8; x.c9;
               x.other; x.missing; x.total; x.changed]))
          done
        | _ -> assert false) regions);
    Sys.rename part out
  | _ -> failwith "expected codes OUT, or sphere|ellipsoid RASTERS BOUNDARIES SHAPE YEAR,YEAR,YEAR,YEAR,YEAR,YEAR OUT.csv"
