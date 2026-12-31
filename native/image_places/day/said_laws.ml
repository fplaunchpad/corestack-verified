(* Laws for a reader in the numbers of the question: what the whole reply is, and in which order the lists of an image stand on the line. They speak of the definition
   alone, so they hold also where it and the second statement are changed alike. What a node may be and the way at a split is said by node_laws.ml of native/stored_forest. *)
open Bigint

(* The reply to a question that is not refused is a 0, the figure, the reason and the zone, and nothing behind them. The zone is the first that the area touches. *)
let (reply_told @ total) (c : {c : Day_asked.day | Day_spec.refusal c = 0Z}) :
    {u : unit | let zone = Day_spec.zone_touched (Day_asked.outline_of c.Day_asked.area) c.Day_asked.zones in let a = Day_spec.told_for c zone in Question_spec.answer c === [ Some 0Z; a.Forest_spec.number; Some a.Forest_spec.why; zone ]} =
  Question_spec.answer_def c; Day_spec.told_with_def c (Day_spec.zone_touched (Day_asked.outline_of c.Day_asked.area) c.Day_asked.zones)
(* The images stand on the line one after the other, each with its time and its lists, the first list first, and each number of a list is one word. *)
let (lists_words @ total) (i : Day_asked.sheets) (images : Day_asked.sheets list) (v : t option) (q : t option list) (r : t option list list) (l : Word_spec.word list) :
    {ok : unit | Day_asked.put_weather [] l === l && Day_asked.put_weather (i :: images) l === Word_spec.Word (Some i.Day_asked.at) :: Day_asked.put_sheets i.Day_asked.stored (Day_asked.put_weather images l)
      && Day_asked.put_sheets [] l === l && Day_asked.put_sheets ([] :: r) l === Day_asked.put_sheets r l && Day_asked.put_sheets ((v :: q) :: r) l === Word_spec.Word v :: Day_asked.put_sheets (q :: r) l} =
  Day_asked.put_weather_def [] l; Day_asked.put_weather_def (i :: images) l; Day_asked.put_sheets_def [] l; Day_asked.put_sheets_def ([] :: r) l; Day_asked.put_sheets_def ((v :: q) :: r) l; Day_asked.put_sheets_def (q :: r) l;
  Pet_asked.put_values_def [] (Day_asked.put_sheets r l); Pet_asked.put_values_def (v :: q) (Day_asked.put_sheets r l)
