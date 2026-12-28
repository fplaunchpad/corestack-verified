(* The numbers of the input and of the output, and what they stand for.

   The input is an array of numbers, its words. Watersheds follow one another in it. The output has one
   line for each result, a name and a number. The characters of numbers are in [digits.ml]. *)
open Values
open Spelled
open Report_spec

(* {1 One watershed in the words} *)

(* A number, a list of numbers, or a list of lists. A list is its length and then its things. *)
type piece = One of int | Row of int iarray | Rows of int iarray iarray

(* The pieces of an input in the order of the README. *)
let[@def] pieces (i : input) = [
  One i.n; One i.k;
  One i.least; One i.drop; One i.crit; One i.level; One i.weeks; One i.sure; One i.peak; One i.by; One i.dates;
  One i.farmland;
  Row i.rain; Row i.kharif; Row i.runoff; Row i.storage; Row i.intensity; Row i.one; Row i.two; Row i.three;
  Rows i.labels;
  Row i.spell; Row i.onset; Row i.ndvi; Row i.season ]

(* The words from place [k] up to [e] are these pieces, one after another. The number is the most lists that a
   list may have, and no text is as long. *)
let[@def] rec stand (w : words @ immutable total) (k : int) (l : piece list) (e : int) =
  match l with
  | [] -> k = e && 0 <= k && k <= Iarray.length w
  | One v :: later -> there w k && item w k = v && stand w (k + 1) later e
  | Row a :: later -> row_is w k a && stand w (row_end w k) later e
  | Rows a :: later -> list_is (row_is w) (row_end w) w k a && stand w (list_end 1_000_000_000_000_000 (row_end w) w k) later e

(* {1 The same from the side of the reader}  Where each list begins, and that it is all there. *)

(* The place of list [list] of the watershed at [k], from 0 for [rain] to 12 for [season]. For 13 it is
   the place after the watershed. It is -1 when the words are too few or a length is no length. *)
let[@def] rec start (w : words @ immutable total) (k : int) (list : int) =
  if list <= 0 then next w k 12
  else if list = 9 then list_end 1_000_000_000_000_000 (row_end w) w (start w k 8)
  else row_end w (start w k (list - 1))
[@@decreases let list : int = list in if 0 < list then list else 0]

let[@def] is_input (w : words @ immutable total) (k : int) (i : input) =
  i.n = item w k && i.k = item w (k + 1) && i.least = item w (k + 2) && i.drop = item w (k + 3) && i.crit = item w (k + 4) && i.level = item w (k + 5)
  && i.weeks = item w (k + 6) && i.sure = item w (k + 7) && i.peak = item w (k + 8) && i.by = item w (k + 9) && i.dates = item w (k + 10) && i.farmland = item w (k + 11)
  && row_is w (start w k 0) i.rain && row_is w (start w k 1) i.kharif && row_is w (start w k 2) i.runoff && row_is w (start w k 3) i.storage
  && row_is w (start w k 4) i.intensity && row_is w (start w k 5) i.one && row_is w (start w k 6) i.two && row_is w (start w k 7) i.three
  && list_is (row_is w) (row_end w) w (start w k 8) i.labels
  && row_is w (start w k 9) i.spell && row_is w (start w k 10) i.onset && row_is w (start w k 11) i.ndvi && row_is w (start w k 12) i.season

(* {1 The lines of the output} *)

type line = { name : string; value : Bigint.t option }

let[@def] small (name : string) (v : int) = { name; value = Some (Bigint.of_int v) }

(* The lines of watershed [number]. The names and their order are those of the README. *)
let[@def] lines (number : int) (answer : report option) =
  small "watershed" number :: (match answer with
  | None -> [{ name = "refused"; value = None }]
  | Some r -> [
    small "rain_mean" r.rain_mean; small "runoff_mean" r.runoff_mean; small "storage_mean" r.storage_mean;
    small "rain_trend" r.rain_trend; small "intensity_trend" r.intensity_trend; small "ground_trend" r.ground_trend; small "ndvi_trend" r.ndvi_trend;
    small "intensity_mean" r.intensity_mean; small "intensity_slope" r.intensity_slope; small "kharif_share" r.kharif_share;
    { name = "one_share"; value = Some r.one_share }; { name = "two_share"; value = Some r.two_share }; { name = "three_share"; value = Some r.three_share };
    small "drought_category" r.drought_category; small "drought_weeks" r.drought_weeks; small "spell_mean" r.spell_mean; small "spell_max" r.spell_max;
    small "onset_range" r.onset_range; small "onset_first" r.onset_first; small "onset_last" r.onset_last;
    small "ndvi_mean" r.ndvi_mean; small "ndvi_slope" r.ndvi_slope ])
