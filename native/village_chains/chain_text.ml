(* From the characters of the input to those of the output. Definition. Lines, words and numbers are those of text_spec.ml in native/village_texts. *)
open Text_spec

let[@def] reply_line (t : text) : text = line_text (Chain_spec.chain_reply (words_of (cut t)))
let[@def] rec reply_lines (l : text list) : text list = match l with [] -> [] | t :: later -> reply_line t :: reply_lines later
(* One line for each line of the input, each with its line feed. *)
let[@def] given_out (b : characters) : text list = reply_lines (lines_from b 0)
