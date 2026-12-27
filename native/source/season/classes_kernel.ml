(* From an outline, images, daily rain and land cover maps to the drought classes of each year. *)
open Weather_spec
open Weather_laws
open Classes_spec

let (same_drought @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (maps : Pixel_spec.maps) (ground : Stages.Zone.areas) (j : {j : int | 0 <= j && j < 80 && j < count i.seasons})
    (d : {d : Season_join.drought | Pixel_kernel.is_drought d x maps ground j}) : {u : unit | is_drought i l maps ground d j} =
  Pixel_kernel.is_drought_def d x maps ground j; Pixel_spec.is_season_def d.season x maps ground j;
    Shared_season.cut_def d.season x j;
  Shared_season.season_is_exact i l x j d.season; is_drought_def i l maps ground d j

let rec (same_droughts @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (maps : Pixel_spec.maps) (ground : Stages.Zone.areas) (j : {j : int | 0 <= j}) (m : {m : int | m <= 80 && m <=
      count i.seasons})
    (ds : {ds : Season_join.drought list | Pixel_kernel.are_droughts ds x maps ground j m}) : {u : unit
      | are_droughts i l maps ground ds j m} =
  Pixel_kernel.are_droughts_def ds x maps ground j m; are_droughts_def i l maps ground ds j m;
  match ds with [] -> () | d :: rest -> same_drought i l x maps ground j d; same_droughts i l x maps ground (j + 1) m rest

(* The first year from [j] on with more than 10,000 km2. *)
let rec (large @ total) (i : {i : input | good_sizes i}) (l : map list) (j : {j : int | 0 <= j && j <= 80})
    (here : ((k : {k : int | 0 <= k && k <= 80 && j + k <= 80}) -> {u : unit | map_at l k === map_at i.maps (j + k)}) @ total) :
    {o : int option | match o with None -> true | Some k -> lacks i (Large k)} =
  match l with
  | [] -> None
  | m :: rest ->
    ghost_ (here 0; map_at_def l 0; lacks_def i (Large j));
    if 100_000_000_000_000 < land_in m.values i.width i.ground (Iarray.length i.ground) then Some j
    else if j = 80 then None
    else large i rest (j + 1) (fun k -> here (k + 1); map_at_def l (k + 1))

(* Library code that fills an array wrongly ends here, so that no answer is held back without a reason. *)
let wrong () = failwith "library code went wrong"

let run (i : input) : {a : answer | is_answer i a} =
  if not (same_name i.name i.weather.name) then begin let a = Other_name in ghost_ (is_answer_def i a); a end
  else match Weather_kernel.run i.weather with
  | Refused c -> let a = No_weather c in ghost_ (Weather_spec.right_def i.weather (Refused c); is_answer_def i a); a
  | Weather (l, x) ->
    ghost_ (Weather_spec.right_def i.weather (Weather (l, x)));
    if not (same_years i.maps i.weather.seasons 0) then begin let a = Other_years in ghost_ (is_answer_def i a); a end
    else if not (good_sizes i) then begin let l = Sizes in let a = No_land l in ghost_ (lacks_def i l; is_answer_def i a); a end
    else begin
      let r = Pixel_kernel.run (values i.maps) i.width i.ground x in
      if r.accepted then begin
        let f = { lists = l; weather = x; pixels = r } in
        let a = Figures f in
        ghost_ (
          let n = count i.weather.seasons in let m = Iarray.length r.maps in
          good_def i.weather; satisfies_def i.weather Years;
          Season_spec.good_weather_def x n; Season_spec.good_weather_def x m;
          same_droughts i.weather l x r.maps r.ground 0 n r.drought; is_answer_def i a);
        a
      end else match large i i.maps 0 (fun k -> ()) with
        | Some j -> let a = No_land (Large j) in ghost_ (is_answer_def i a); a
        | None -> wrong ()
    end
