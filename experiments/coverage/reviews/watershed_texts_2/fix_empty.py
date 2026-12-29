"""Fix for section 12 without a figure: with F = 0 the watersheds are not counted one by one, so W can be of any size. Definition and one lemma; the second statement stays."""
C=[(201,'fix',[
('pattern_spec.ml','''          | Table (table, rest) ->
            (match watersheds_of kinds n rest with''','''          | Table (table, rest) ->
            (* Without a figure a watershed has no word, so their number is not counted down: it could be of any size. *)
            if figures = 0Z then
              (match rest with
               | _ :: _ -> refuse 2Z
               | [] -> if is_from_to 0Z unknown 1Z && is_table (ten_to 300Z) figures table then refuse 12Z else refuse 11Z)
            else
            (match watersheds_of kinds n rest with'''),
('pattern_laws.ml','let (pattern_told @ total)','''(* Without a figure the watersheds take no word. *)
let rec (no_words @ total) (l : word list) (w : t) (n : t) : {u : unit | not (number_at l 3Z = 0Z) || watersheds_fit l w n === (w = amount l)} =
  watersheds_fit_def l w n; entries_fit_def l 1Z w; watershed_end_def l w; figure_at_def l 1Z w (number_at l 3Z + 1Z);
  if n <= 0Z then () else no_words l (watershed_end l w) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let (pattern_told @ total)'''),
('pattern_laws.ml','''         | Table (table, b) ->
           watersheds_read''','''         | Table (table, b) ->
           if figures = 0Z then begin
             no_words l (watersheds_at l) n; amount_rest l (watersheds_at l); amount_def b; (match b with [] -> () | _ :: more -> amount_up more);
             table_is l (table_at l) table; argument_is l 1Z 0Z 1Z; outside_def 1Z figures 1_000Z end
           else begin
           watersheds_read'''),
('pattern_laws.ml','all_told l table (watersheds_at l) all a 1Z end))\n','all_told l table (watersheds_at l) all a 1Z end) end)\n'),
])]
