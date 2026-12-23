(* Adapter to GeoCaml's JSON-independent parser and a centre-based polygon mask. *)
module Json = struct
  type t = Yojson.Safe.t
  let rec find t ks = match t,ks with
    | _,[] -> Some t
    | `Assoc xs,k::rest -> Option.bind (List.assoc_opt k xs) (fun v -> find v rest)
    | _ -> None
  let err = Error (`Msg "unexpected GeoJSON type")
  let to_string = function `String s -> Ok s | _ -> err
  let string s = `String s
  let to_float = function `Float f -> Ok f | `Int i -> Ok (float i) | _ -> err
  let float f = `Float f
  let to_int = function `Int i -> Ok i | _ -> err
  let int i = `Int i
  let to_list f = function `List l -> Ok (List.map f l) | _ -> err
  let list f l = `List (List.map f l)
  let to_array f = function `List l -> Ok (Array.of_list (List.map f l)) | _ -> err
  let array f a = `List (Array.to_list (Array.map f a))
  let to_obj = function `Assoc l -> Ok l | _ -> err
  let obj l = `Assoc l
  let null = `Null
  let is_null = function `Null -> true | _ -> false
end
module G = Geojson.Make(Json)
type poly = float array array array
type region = {uid:string; polygons:poly array; props:Json.t}
let str j k = match Json.find j k with Some (`String s) -> s | _ -> failwith (String.concat "." k)
let read file =
  let j = Yojson.Safe.from_file file in
  let g = match G.of_json j with Ok t -> t | Error (`Msg m) -> failwith m in
  let fs = match G.geojson g with G.FeatureCollection fc -> G.Feature.Collection.features fc
    | _ -> failwith "expected FeatureCollection" in
  let seen = Hashtbl.create 32 in
  let region f =
    let props = Option.get (G.Feature.properties f) in
    let uid = str props ["uid"] in
    if uid="" || Hashtbl.mem seen uid then failwith "missing or duplicate uid";
    Hashtbl.add seen uid ();
    let polygons = match G.Geometry.geometry (Option.get (G.Feature.geometry f)) with
      | G.Geometry.Polygon p -> [|G.Geometry.Polygon.to_positions p|]
      | G.Geometry.MultiPolygon p -> G.Geometry.MultiPolygon.to_positions p
      | _ -> failwith "expected polygon or multipolygon" in
    if Array.length polygons=0 then failwith "empty geometry";
    Array.iter (fun rings ->
      if Array.length rings=0 then failwith "empty polygon";
      Array.iter (fun r ->
        if Array.length r<4 || r.(0)<>r.(Array.length r-1) ||
           Array.exists (fun p -> Array.length p<>2 || not (Array.for_all Float.is_finite p)) r
        then failwith "invalid 2D ring") rings) polygons;
    {uid;polygons;props}
  in
  if fs=[] then failwith "empty collection";
  (j,List.map region fs)
let in_ring x y r =
  let inside=ref false in
  for i=1 to Array.length r - 1 do
    let a=r.(i-1) and b=r.(i) in
    if (a.(1)>y)<>(b.(1)>y) &&
       x < a.(0)+.(y-.a.(1))*.(b.(0)-.a.(0))/.(b.(1)-.a.(1))
    then inside:=not !inside
  done; !inside
let contains g x y = Array.exists (fun rings ->
  let yes=ref (in_ring x y rings.(0)) in
  for i=1 to Array.length rings-1 do if in_ring x y rings.(i) then yes:=false done;
  !yes) g.polygons
let area g =
  let ring r =
    let n=ref 0. and x=r.(0).(0) and y=r.(0).(1) in
    for i=1 to Array.length r-1 do
      let a=r.(i-1) and b=r.(i) in
      n:= !n +. (a.(0)-.x)*.(b.(1)-.y) -. (b.(0)-.x)*.(a.(1)-.y)
    done; abs_float !n /. 2. in
  Array.fold_left (fun sum rs ->
    let s=ref (ring rs.(0)) in
    for i=1 to Array.length rs-1 do s:= !s -. ring rs.(i) done;
    if !s<=0. then failwith "nonpositive area";sum +. !s) 0. g.polygons
