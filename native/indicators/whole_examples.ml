(* Examples of whole inputs, proved in numbers. Both definitions could hold the same wrong number or take
   the same wrong argument, as [least] where the rule has 1, and agree. Here each figure has its value for
   an input in which the arguments and the lists all differ. *)
open Values
open Plain
open Plain_report

let gone : {m : int | m = Tools.missing && m = -1_000_000_000_000} = Tools.missing

(* {1 Lists of three} *)

let[@def] big (a : int iarray) (i : int) = if item a i <> -1_000_000_000_000 then Bigint.of_int (item a i) else 0Z
let[@def] one (a : int iarray) (i : int) = if item a i <> -1_000_000_000_000 then 1Z else 0Z

let (three @ total) (a : int iarray) :
    {u : unit | Bigint.equal (add (here a) (item a) 0 3) (Bigint.add (big a 0) (Bigint.add (big a 1) (big a 2)))
      && Bigint.equal (number (here a) 0 3) (Bigint.add (one a 0) (Bigint.add (one a 1) (one a 2)))} =
  let h = here a in
  number_def h 0 3; add_def h (item a) 0 3; add_def h (item a) 1 3; add_def h (item a) 2 3; add_def h (item a) 3 3;
  add_def h single 0 3; add_def h single 1 3; add_def h single 2 3; add_def h single 3 3; single_def 0; single_def 1; single_def 2;
  here_def a 0; here_def a 1; here_def a 2; big_def a 0; big_def a 1; big_def a 2; one_def a 0; one_def a 1; one_def a 2

(* {1 Means and shares}  Three years and one date. Of each list two or three values are there. *)

let rain : int iarray = [: 10; -1_000_000_000_000; 13 :]
let kharif : int iarray = [: 5; 9; 4 :]
let runoff : int iarray = [: 1; 2; -1_000_000_000_000 :]
let storage : int iarray = [: -3; -1_000_000_000_000; -4 :]
let intensity : int iarray = [: 15_000; 15_001; -1_000_000_000_000 :]
let first_crop : int iarray = [: 300; 100; -1_000_000_000_000 :]
let second_crop : int iarray = [: 7; -1_000_000_000_000; 8 :]
let third_crop : int iarray = [: 0; 0; 1 :]
let spell : int iarray = [: 1; 2; 2 :]
let ndvi : int iarray = [: 7 :]
let season : int iarray = [: 1 :]
let nothing : int iarray = [: -1_000_000_000_000; -1_000_000_000_000; -1_000_000_000_000 :]
let no_labels : int iarray iarray = [: nothing; nothing; nothing :]

let[@def] sample (least : int) : input = {
  n = 3; k = 1; rain; kharif; runoff; storage; intensity; one = first_crop; two = second_crop; three = third_crop; farmland = 1_000; labels = no_labels; spell; onset = nothing;
  ndvi; season; least; drop = 0; crit = 0; level = 0; weeks = 5; sure = 0; peak = 0; by = 0; dates = 1 }

let (values @ total) () : {u : unit | item rain 0 = 10 && item rain 1 = -1_000_000_000_000 && item rain 2 = 13 && item kharif 0 = 5 && item kharif 1 = 9 && item kharif 2 = 4
    && item runoff 0 = 1 && item runoff 1 = 2 && item runoff 2 = -1_000_000_000_000 && item storage 0 = -3 && item storage 1 = -1_000_000_000_000 && item storage 2 = -4
    && item intensity 0 = 15_000 && item intensity 1 = 15_001 && item intensity 2 = -1_000_000_000_000
    && item first_crop 0 = 300 && item first_crop 1 = 100 && item first_crop 2 = -1_000_000_000_000 && item second_crop 0 = 7 && item second_crop 1 = -1_000_000_000_000 && item second_crop 2 = 8
    && item third_crop 0 = 0 && item third_crop 1 = 0 && item third_crop 2 = 1 && item spell 0 = 1 && item spell 1 = 2 && item spell 2 = 2} =
  item_def rain 0; item_def rain 1; item_def rain 2; item_def kharif 0; item_def kharif 1; item_def kharif 2; item_def runoff 0; item_def runoff 1; item_def runoff 2;
  item_def storage 0; item_def storage 1; item_def storage 2; item_def intensity 0; item_def intensity 1; item_def intensity 2;
  item_def first_crop 0; item_def first_crop 1; item_def first_crop 2; item_def second_crop 0; item_def second_crop 1; item_def second_crop 2;
  item_def third_crop 0; item_def third_crop 1; item_def third_crop 2; item_def spell 0; item_def spell 1; item_def spell 2

(* A list of three has the sum [s] and [c] values. *)
let (sums @ total) (a : int iarray) (s : {s : Bigint.t | s === Bigint.add (big a 0) (Bigint.add (big a 1) (big a 2))})
    (c : {c : Bigint.t | c === Bigint.add (one a 0) (Bigint.add (one a 1) (one a 2))}) :
    {u : unit | Bigint.equal (add (here a) (item a) 0 3) s && Bigint.equal (number (here a) 0 3) c} = three a

let (parts @ total) (a : int iarray) : {u : unit | big a 0 === (if item a 0 <> -1_000_000_000_000 then Bigint.of_int (item a 0) else 0Z)
    && big a 1 === (if item a 1 <> -1_000_000_000_000 then Bigint.of_int (item a 1) else 0Z) && big a 2 === (if item a 2 <> -1_000_000_000_000 then Bigint.of_int (item a 2) else 0Z)
    && one a 0 === (if item a 0 <> -1_000_000_000_000 then 1Z else 0Z) && one a 1 === (if item a 1 <> -1_000_000_000_000 then 1Z else 0Z)
    && one a 2 === (if item a 2 <> -1_000_000_000_000 then 1Z else 0Z)} =
  big_def a 0; big_def a 1; big_def a 2; one_def a 0; one_def a 1; one_def a 2

let (mean_of_three @ total) (unit : Bigint.t) (a : int iarray) (least : int) (q : int) (s : {s : Bigint.t | s === Bigint.add (big a 0) (Bigint.add (big a 1) (big a 2))})
    (c : {c : Bigint.t | c === Bigint.add (one a 0) (Bigint.add (one a 1) (one a 2))}) :
    {u : unit | is_mean unit a 3 least q = is_quotient unit s c c least (Bigint.of_int q)} =
  is_mean_def unit a 3 least q; sums a s c

(* Rain 11.5, runoff 1.5, storage -3.5, cropping 15000.5 and spells 5/3. A half goes up. *)
let (means @ total) (least : {l : int | l = 2 || l = 3}) (r : {r : report | says_means (sample least) r}) :
    {u : unit | r.spell_mean = 16_667 && r.ndvi_mean = 7
      && (if least = 2 then r.rain_mean = 12 && r.runoff_mean = 2 && r.storage_mean = -3 && r.intensity_mean = 15_001
          else r.rain_mean = -1_000_000_000_000 && r.runoff_mean = -1_000_000_000_000 && r.storage_mean = -1_000_000_000_000 && r.intensity_mean = -1_000_000_000_000)} =
  let i = sample least in
  sample_def least; says_means_def i r; values (); parts rain; parts runoff; parts storage; parts intensity; parts spell;
  let (mean @ total) (unit : Bigint.t) (a : int iarray) (q : int) (s : {s : Bigint.t | s === Bigint.add (big a 0) (Bigint.add (big a 1) (big a 2))})
      (c : {c : Bigint.t | c === Bigint.add (one a 0) (Bigint.add (one a 1) (one a 2))}) : {u : unit | is_mean unit a 3 least q = is_quotient unit s c c least (Bigint.of_int q)} =
    mean_of_three unit a least q s c in
  mean 1Z rain r.rain_mean 23Z 2Z; mean 1Z runoff r.runoff_mean 3Z 2Z; mean 1Z storage r.storage_mean (-7Z) 2Z; mean 1Z intensity r.intensity_mean 30_001Z 2Z;
  mean 10_000Z spell r.spell_mean 5Z 3Z;
  is_quotient_def 1Z 23Z 2Z 2Z least (Bigint.of_int r.rain_mean); is_quotient_def 1Z 3Z 2Z 2Z least (Bigint.of_int r.runoff_mean); is_quotient_def 1Z (-7Z) 2Z 2Z least (Bigint.of_int r.storage_mean);
  is_quotient_def 1Z 30_001Z 2Z 2Z least (Bigint.of_int r.intensity_mean); is_quotient_def 10_000Z 5Z 3Z 3Z least (Bigint.of_int r.spell_mean);
  Exactly.rounds_def 1Z 23Z 2Z (Bigint.of_int r.rain_mean); Exactly.rounds_def 1Z 3Z 2Z (Bigint.of_int r.runoff_mean); Exactly.rounds_def 1Z (-7Z) 2Z (Bigint.of_int r.storage_mean);
  Exactly.rounds_def 1Z 30_001Z 2Z (Bigint.of_int r.intensity_mean); Exactly.rounds_def 10_000Z 5Z 3Z (Bigint.of_int r.spell_mean);
  let h = here ndvi in
  is_mean_def 1Z ndvi 1 1 r.ndvi_mean; number_def h 0 1; add_def h (item ndvi) 0 1; add_def h (item ndvi) 1 1; add_def h single 0 1; add_def h single 1 1; single_def 0; here_def ndvi 0; item_def ndvi 0;
  is_quotient_def 1Z 7Z 1Z 1Z 1 (Bigint.of_int r.ndvi_mean); Exactly.rounds_def 1Z 7Z 1Z (Bigint.of_int r.ndvi_mean)

(* 9 of 23 mm of rain in kharif, from the years with both. Of the farmland of 1000 cm2 one crop has 200 on average, two 7.5, and three 1/3. *)
let (shares @ total) (least : {l : int | l = 2 || l = 3}) (r : {r : report | says_means (sample least) r}) :
    {u : unit | Bigint.equal r.three_share 333Z && (if least = 2 then r.kharif_share = 3_913 && Bigint.equal r.one_share 200_000Z && Bigint.equal r.two_share 7_500Z
        else r.kharif_share = -1_000_000_000_000 && Bigint.equal r.one_share (-1_000_000_000_000Z) && Bigint.equal r.two_share (-1_000_000_000_000Z))} =
  let i = sample least in
  sample_def least; says_means_def i r; values (); parts first_crop; parts second_crop; parts third_crop;
  is_land_def first_crop 3 1_000 least r.one_share; is_land_def second_crop 3 1_000 least r.two_share; is_land_def third_crop 3 1_000 least r.three_share;
  sums first_crop 400Z 2Z; sums second_crop 15Z 2Z; sums third_crop 1Z 3Z;
  is_quotient_def 1_000_000Z 400Z 2_000Z 2Z least r.one_share; is_quotient_def 1_000_000Z 15Z 2_000Z 2Z least r.two_share; is_quotient_def 1_000_000Z 1Z 3_000Z 3Z least r.three_share;
  Exactly.rounds_def 1_000_000Z 400Z 2_000Z r.one_share; Exactly.rounds_def 1_000_000Z 15Z 2_000Z r.two_share; Exactly.rounds_def 1_000_000Z 1Z 3_000Z r.three_share;
  let b = (both kharif) rain in let x = item kharif in let y = item rain in
  is_kharif_def i r.kharif_share; both_def kharif rain 0; both_def kharif rain 1; both_def kharif rain 2; number_def b 0 3; single_def 0; single_def 1; single_def 2;
  add_def b x 0 3; add_def b x 1 3; add_def b x 2 3; add_def b x 3 3; add_def b y 0 3; add_def b y 1 3; add_def b y 2 3; add_def b y 3 3;
  add_def b single 0 3; add_def b single 1 3; add_def b single 2 3; add_def b single 3 3;
  is_quotient_def 10_000Z 9Z 23Z 2Z least (Bigint.of_int r.kharif_share); Exactly.rounds_def 10_000Z 9Z 23Z (Bigint.of_int r.kharif_share)

(* Without farmland, or when it is not known, there is no share. *)
let (no_farmland @ total) (farmland : {f : int | f = 0 || f = -1_000_000_000_000}) (q : {q : Bigint.t | is_land third_crop 3 farmland 1 q}) : {u : unit | Bigint.equal q (-1_000_000_000_000Z)} =
  is_land_def third_crop 3 farmland 1 q; values (); parts third_crop; sums third_crop 1Z 3Z;
  if farmland = 0 then is_quotient_def 1_000_000Z 1Z 0Z 3Z 1 q else is_quotient_def 1_000_000Z 1Z (-3_000_000_000_000Z) 3Z 1 q
