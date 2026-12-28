(* Runs the joined stages on the arrays of reference/inputs.
   Usage: run INPUTS TIMES WORKERS [OUT]. TIMES repeats the watersheds. Not proved: reading the files, taking
   the numbers of each watershed out of them, adding up its class areas, and writing. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

let read dir name wide =
  let s = In_channel.with_open_bin (Filename.concat dir (name ^ ".bin")) In_channel.input_all in
  if wide then Array.init (String.length s / 8) (fun i -> Int64.to_int (String.get_int64_le s (8 * i)))
  else Array.init (String.length s / 4) (fun i -> Int32.to_int (String.get_int32_le s (4 * i)))

let ints n f = (Iarray.init : int -> local_ (int -> int) -> int iarray) n f
let years = 9

type inputs = {
  land_ : Join_spec.terrain; rain : int iarray; et : int iarray;
  areas : int iarray; weather : Season_spec.weather }

let load dir : inputs array =
  let a name = read dir name false in
  let start = a "unit_start" and kind = a "unit_kind" and area = read dir "unit_area" true in
  let bins = a "slope_bin" and rain = a "rain_day" and et = a "et_fortnight" in
  let zones = Array.length start - 1 in
  let days = Array.length rain / zones and f = Array.length et / zones in
  let season name per = let v = a name in
    fun i -> ints (years * per) (fun k -> v.(k * zones + i)) in
  let wr = season "week_rain" 52 and wn = season "week_normal" 52 and spi = season "spi" 22
  and known = season "spi_known" 22 and vci = season "vci" 22 and mai = season "mai" 22
  and onset = season "onset_week" 1 in
  Array.init zones (fun i ->
    let u = start.(i) in let n = start.(i + 1) - u in
    let sum j g = let t = ref 0 in
      for k = u to u + n - 1 do if kind.(3 * k) = g then t := !t + area.(years * k + j) done; !t in
    { land_ = { kind = ints n (fun k -> kind.(3 * (u + k)));
                soil = ints n (fun k -> kind.(3 * (u + k) + 1));
                gradient = ints n (fun k -> bins.(2 * kind.(3 * (u + k) + 2)));
                area = ints (n * years) (fun k -> area.(years * u + k)); years; water_runs_off = true };
      rain = ints days (fun k -> rain.(i * days + k)); et = ints f (fun k -> et.(i * f + k));
      areas = ints (14 * years) (fun k -> let g = k mod 14 + 1 in sum (k / 14) (if g = 14 then 0 else g));
      weather = { rain = wr i; normal = wn i; spi = spi i; spi_known = known i; vci = vci i; mai = mai i; onset = onset i } })

type output = { on : Water_join.balance; off : Water_join.balance; crops : Season_join.crops; drought : Season_join.drought list }

let one x =
  { on = Water_join.water x.land_ x.rain x.et;
    off = Water_join.water { x.land_ with water_runs_off = false } x.rain x.et;
    crops = Season_join.crops x.areas years;
    drought = List.init years (fun j -> if 0 <= j && j < 81 then Season_join.drought x.areas x.weather years j else Season_join.no_drought) }

let write oc (o : output) =
  let list f l = "[" ^ String.concat "," (List.map f l) ^ "]" and i = string_of_int in
  let ints a = list i (Iarray.to_list a) in
  let period (p : Balance_spec.period) = list i [p.first; p.days; p.rain; p.runoff; p.et; Bool.to_int p.known; p.change; Bool.to_int p.storage_known; p.storage] in
  let figures (f : Crops_spec.figures) = list i [f.sown_area; f.kharif_area; f.crop_area; f.per_sown; f.share; f.per_largest] in
  let drought (d : Season_join.drought) = Printf.sprintf "{\"ok\":%b,\"onset\":%d,\"labels\":%s,\"windows\":%s,\"spell\":%d}" d.ok d.season.onset (list i d.labels) (list i d.windows) d.dry_spell in
  Printf.fprintf oc "{\"no_data\":%s,\"ok\":[%b,%b,%b],\"daily\":[%s,%s],\"on\":%s,\"off\":%s,\"crops\":%s,\"drought\":%s}"
    (list i o.on.no_data) o.on.accepted o.off.accepted o.crops.accepted (ints o.on.runoff) (ints o.off.runoff) (list period o.on.periods) (list period o.off.periods)
    (list figures o.crops.figures) (list drought o.drought)

(* [f] of every place below [n], in [workers] processes that take one place after the
   other from a pipe. The answers come back through files. *)
let parallel workers n (f : int -> output) : output array =
  let take, give = Unix.pipe () in
  let worker _ =
    let file = Filename.temp_file "join" ".bin" in
    match Unix.fork () with
    | 0 ->
      Unix.close give;
      let b = Bytes.create 4 in
      let rec work done_ =
        if Unix.read take b 0 4 = 4 then
          let i = Int32.to_int (Bytes.get_int32_le b 0) in work ((i, f i) :: done_)
        else done_ in
      let answers = work [] in
      Out_channel.with_open_bin file (fun oc -> Marshal.to_channel oc answers []); Unix._exit 0
    | pid -> pid, file in
  let all = List.init workers worker in
  Unix.close take;
  let b = Bytes.create 4 in
  for i = 0 to n - 1 do Bytes.set_int32_le b 0 (Int32.of_int i); ignore (Unix.write give b 0 4) done;
  Unix.close give;
  let ends = List.map (fun (pid, file) -> snd (Unix.waitpid [] pid), file) all in
  let out = Array.make n None in
  List.iter (fun (e, file) ->
    if e <> Unix.WEXITED 0 then failwith "a worker stopped";
    let answers : (int * output) list = In_channel.with_open_bin file Marshal.from_channel in
    Sys.remove file; List.iter (fun (i, o) -> out.(i) <- Some o) answers) ends;
  Array.map Option.get out

let () =
  let dir = Sys.argv.(1) and times = int_of_string Sys.argv.(2) and workers = int_of_string Sys.argv.(3) in
  let now = Unix.gettimeofday in
  let t0 = now () in
  let xs = load dir in
  let t1 = now () in
  let n = Array.length xs in
  let out = parallel workers (n * times) (fun i -> one xs.(i mod n)) in
  let t2 = now () in
  Printf.printf "%d workers: read %.3f s, %d watersheds in %.3f s\n" workers (t1 -. t0) (n * times) (t2 -. t1);
  Array.iteri (fun i o -> if o <> out.(i mod n) then failwith "answers differ") out;
  if Array.length Sys.argv > 4 then
    Out_channel.with_open_bin Sys.argv.(4) (fun oc ->
      output_string oc "["; Array.iteri (fun i o -> if i < n then (if i > 0 then output_string oc ","; write oc o)) out; output_string oc "]")
