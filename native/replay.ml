(* Preserve WFS decimal tokens until the final division. The area data do
   not contain pixel histories. No spatial reduction is performed here. *)
open Printf
let field obj k = match obj with
  | `Assoc items -> (match List.filter (fun (name,_) -> name=k) items with
    | [_,v] -> v | _ -> failwith ("missing or repeated field "^k))
  | _ -> failwith "expected object"

let digits = String.for_all (function '0'..'9' -> true | _ -> false)
let decimal = function
  | `Intlit s | `Floatlit s ->
    let m,e = match String.split_on_char 'e' (String.lowercase_ascii s) with
      | [m] -> m,0 | [m;e] -> m,int_of_string e | _ -> failwith "exponent" in
    let a,b = match String.split_on_char '.' m with
      | [a] -> a,"" | [a;b] -> a,b | _ -> failwith "mantissa" in
    if e < -100 || e > 100 || not(digits a && digits b) || String.length s>128 ||
       not(Float.is_finite (float_of_string s)) then invalid_arg "area decimal";
    s, a^b, String.length b - e
  | _ -> failwith "non-numeric area"

let units fields =
  let scale=List.fold_left (fun d (_,_,k)->max d k) 0 fields in
  String.concat " " (List.map (fun (_,v,k)->v ^ String.make (scale-k) '0') fields)

let replace text key value =
  let rec find i =
    if i+String.length key>String.length text then failwith ("missing template key "^key)
    else if String.sub text i (String.length key)=key then i else find (i+1) in
  let i=find 0 in let j=i+String.length key in
  String.sub text 0 i ^ value ^ String.sub text j (String.length text-j)

let run file dir exe =
  let _,regions=Geo.read file in
  let features=match field (Raw.from_file file) "features" with
    | `List fs->fs | _->failwith "features" in
  let input=Buffer.create 1024 in
  let rows=List.map2 (fun (g:Geo.region) f ->
    let uid=g.uid and p=field f "properties" in
    if not(String.for_all (function '0'..'9'|'_'->true|_->false) uid)
       || field p "uid" <> `Stringlit ("\""^uid^"\"") then failwith "invalid UID";
    let den=field p "total_cropable_area_ever_hydroyear_2017_2025" in
    uid, Array.init 9 (fun i->
      let y=i+2017 in
      let areas=List.map (fun name->field p (sprintf "%s_cropped_area_%d" name y)) Pipeline.names in
      let fields=List.map decimal (areas@[den]) in
      let reported,_,_=decimal (field p (sprintf "cropping_intensity_%d" y)) in
      bprintf input "%s\n" (units fields);
      List.map (fun (s,_,_)->s) fields,reported)) regions features in
  let lines=ref (Pipeline.lean_output exe (Buffer.contents input) "areas") in
  let csv=Buffer.create 4096 and stats=Buffer.create 1024 in
  bprintf csv "uid,year,kharif,non_kharif,double,triple,ever,reported,replay,annual_denominator_ratio,abs_error\n";
  bprintf stats "uid,slope_2017_22,slope_2017_25,opposite_sign,MK_6,MK_9\n";
  let flips=ref 0 and changes=ref 0 and worst=ref 0. in
  let series,tests=List.split(List.map (fun (uid,annual)->
    let rounded=Array.make 9 0. in
    let data=Array.mapi (fun i (fields,reported)->
      let line=List.hd !lines in lines:=List.tl !lines;
      let n,d,a=match String.split_on_char ' ' line with
        | [n;d;a]->float_of_string n,float_of_string d,float_of_string a
        | _->failwith "invalid kernel output" in
      if d<=0. then failwith "this report requires a positive union";
      let value=n/.d and obs=float_of_string reported in
      let diff=abs_float(value-.obs) in
      if not(Float.is_finite diff) then failwith "non-finite ratio";
      worst:=max !worst diff;
      rounded.(i)<-Stats.round2 obs;
      bprintf csv "%s,%d,%s,%s,%.17g,%s,%.17g\n" uid (i+2017) (String.concat "," fields)
        reported value (if a=0. then "" else Export.number(n/.a)) diff;
      `List (`Int (2017+i)::List.map (fun s->`Float (float_of_string s)) fields @ [`Float obs;`Float value])) annual in
    let x,m=Stats.trend (Array.sub rounded 0 6) and y,n=Stats.trend rounded in
    let flip=if x*.y<0. then (incr flips;"True") else "False" in
    if m<>n then incr changes;
    bprintf stats "%s,%.17g,%.17g,%s,%s,%s\n" uid x y flip m n;
    (uid,`List (Array.to_list data)),(uid,`Assoc ["uid",`String uid;
      "slope_2017_22",`String (Export.number x);"slope_2017_25",`String (Export.number y);
      "opposite_sign",`String flip;"MK_6",`String m;"MK_9",`String n])) rows) in
  if !lines<>[] then failwith "surplus kernel output";
  let total=List.length rows in
  let payload=Yojson.Safe.to_string (`List [`Assoc series;`Assoc tests]) in
  let html=In_channel.with_open_text "view.html.in" In_channel.input_all in
  let html=List.fold_left (fun s (k,v)->replace s k v) html
    ["__SERIES__",payload;"__WORST__",sprintf "%.4g" !worst;
     "__ROWS__",string_of_int (9*total);"__COUNT__",string_of_int total;
     "__FINDING__",sprintf "%d of %d slopes switch sign. %d test labels change." !flips total !changes] in
  Unix.mkdir dir 0o755;
  let save name data=Export.write (Filename.concat dir name) data in
  save "replay.csv" (Buffer.contents csv);
  save "checked-trends.csv" (Buffer.contents stats);
  save "Chintamani.html" html;
  printf "%d ratios, max absolute error %.17g, %d reversals, %d changed labels\n"
    (9*total) !worst !flips !changes
