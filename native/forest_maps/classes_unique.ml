(* Program B: the definition has one answer for a file, so what is proved of an answer is what the program gives. *)
open Bytes_spec
open Bytes_laws
open Classes_spec
open Classes_laws
open Classes_page

(* What is right for pixel [i], as [result_told] says it, holds for one number only. *)
let (only_result @ total) (b : bytes) (m : {m : made | made_from b m}) (i : {i : int | 0 <= i && i < m.pixels})
    (c : {c : int | if use_at b m.pixels i = 0 then c = 0 else if risk_at b i = -1 then c = -1 else 1 <= c && Says.first b 2 >= Bigint.of_int c && Scale.holds (Bigint.of_int m.upper_) (classes b) (Bigint.of_int (risk_at b i)) c}) :
    {u : unit | c = class_at b i} = ghost_ (
  result_told b m i; if use_at b m.pixels i = 0 || risk_at b i = -1 then () else only_class b m i c)
(* Two answers for one file have the same page. OUT has no part that depends on the answer: it is [out b]. *)
let (only_one @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n}) : {u : unit | m.pixels = n.pixels && m.upper_ = n.upper_ && page (Made m) === page (Made n)} = ghost_ (
  opened b m; opened b n; page_def (Made m); page_def (Made n))
(* A reason of which there is a fault, and none that comes before it, is the one that is said. *)
let (only_reason @ total) (b : bytes) (why : {w : reason | refused b === Some w}) (other : reason)
    (f : {f : Classes_refusals.Fault.fault | Classes_refusals.Fault.wrong b f && Classes_refusals.Fault.rank f = Classes_refusals.Fault.rank_said other})
    (first : ((g : {g : Classes_refusals.Fault.fault | Classes_refusals.Fault.wrong b g}) -> {u : unit | Classes_refusals.Fault.rank_said other <= Classes_refusals.Fault.rank g}) @ total) : {u : unit | other === why} =
  Classes_refusals.first_told b why f; first (Classes_refusals.something_wrong b why); Classes_refusals.Fault.rank_said_def why; Classes_refusals.Fault.rank_said_def other
