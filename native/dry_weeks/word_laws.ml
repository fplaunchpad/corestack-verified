(* A cause as text: the letters of question_spec.ml are those of plain.ml. *)
open Bigint
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Text_laws

(* A text of so many characters in front of another. *)
let (none_first @ total) (b : text) : {u : unit | append [] b === b} = append_def [] b
let (first_1 @ total) (c1 : int) (b : text) : {u : unit | append [ c1 ] b === c1 :: b} = append_def [ c1 ] b; none_first b
let (first_2 @ total) (c1 : int) (c2 : int) (b : text) : {u : unit | append [ c1; c2 ] b === c1 :: c2 :: b} = append_def [ c1; c2 ] b; first_1 c2 b
let (first_3 @ total) (c1 : int) (c2 : int) (c3 : int) (b : text) : {u : unit | append [ c1; c2; c3 ] b === c1 :: c2 :: c3 :: b} = append_def [ c1; c2; c3 ] b; first_2 c2 c3 b
let (first_4 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4 ] b === c1 :: c2 :: c3 :: c4 :: b} = append_def [ c1; c2; c3; c4 ] b; first_3 c2 c3 c4 b
let (first_5 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (c5 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4; c5 ] b === c1 :: c2 :: c3 :: c4 :: c5 :: b} = append_def [ c1; c2; c3; c4; c5 ] b; first_4 c2 c3 c4 c5 b
let (first_6 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (c5 : int) (c6 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4; c5; c6 ] b === c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: b} = append_def [ c1; c2; c3; c4; c5; c6 ] b; first_5 c2 c3 c4 c5 c6 b
let (first_7 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (c5 : int) (c6 : int) (c7 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4; c5; c6; c7 ] b === c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: b} = append_def [ c1; c2; c3; c4; c5; c6; c7 ] b; first_6 c2 c3 c4 c5 c6 c7 b
let (first_8 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (c5 : int) (c6 : int) (c7 : int) (c8 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4; c5; c6; c7; c8 ] b === c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: b} = append_def [ c1; c2; c3; c4; c5; c6; c7; c8 ] b; first_7 c2 c3 c4 c5 c6 c7 c8 b
let (first_9 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (c5 : int) (c6 : int) (c7 : int) (c8 : int) (c9 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4; c5; c6; c7; c8; c9 ] b === c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: b} = append_def [ c1; c2; c3; c4; c5; c6; c7; c8; c9 ] b; first_8 c2 c3 c4 c5 c6 c7 c8 c9 b
let (first_10 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (c5 : int) (c6 : int) (c7 : int) (c8 : int) (c9 : int) (c10 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4; c5; c6; c7; c8; c9; c10 ] b === c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: b} = append_def [ c1; c2; c3; c4; c5; c6; c7; c8; c9; c10 ] b; first_9 c2 c3 c4 c5 c6 c7 c8 c9 c10 b
let (first_11 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (c5 : int) (c6 : int) (c7 : int) (c8 : int) (c9 : int) (c10 : int) (c11 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11 ] b === c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: b} = append_def [ c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11 ] b; first_10 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 b
let (first_12 @ total) (c1 : int) (c2 : int) (c3 : int) (c4 : int) (c5 : int) (c6 : int) (c7 : int) (c8 : int) (c9 : int) (c10 : int) (c11 : int) (c12 : int) (b : text) : {u : unit | append [ c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12 ] b === c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: c12 :: b} = append_def [ c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12 ] b; first_11 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 b
let rec (join @ total) (a : text) (b : text) (c : text) : {u : unit | append (append a b) c === append a (append b c)} =
  append_def a b; append_def a (append b c); append_def (append a b) c; match a with [] -> () | _ :: later -> join later b c
let rec (nothing_after @ total) (a : text) : {u : unit | append a [] === a} = append_def a []; match a with [] -> () | _ :: later -> nothing_after later

let (level_is @ total) (v : {v : t | 0Z <= v && v <= 2Z}) (b : text) : {u : unit | append (level_word v) b === level_says v b} =
  level_word_def v; level_says_def v b; normal_def b; moderate_def b; severe_def b; first_6 110 111 114 109 97 108 b; first_8 109 111 100 101 114 97 116 101 b; first_6 115 101 118 101 114 101 b
let (class_is @ total) (v : {v : t | 1Z <= v && v <= 3Z}) (b : text) : {u : unit | append (class_word v) b === (if v = 1Z then mild b else if v = 2Z then moderate b else severe b)} =
  class_word_def v; mild_def b; moderate_def b; severe_def b; first_4 109 105 108 100 b; first_8 109 111 100 101 114 97 116 101 b; first_6 115 101 118 101 114 101 b
let (plus_is @ total) (b : text) : {u : unit | append (plus ()) b === and_also b} = plus_def (); and_also_def b; first_3 32 43 32 b
let (dry_is @ total) (b : text) : {u : unit | append (dry_words ()) b === dry_spell b} = dry_words_def (); dry_spell_def b; first_9 100 114 121 32 115 112 101 108 108 b
let (scanty_is @ total) (b : text) : {u : unit | append (scanty_words ()) b === scanty_rain b} = scanty_words_def (); scanty_rain_def b; first_11 115 99 97 110 116 121 32 114 97 105 110 b
let (spi_is @ total) (b : text) : {u : unit | append (spi_word ()) b === spi b} = spi_word_def (); spi_def b; first_3 83 80 73 b

let (triggers_are @ total) (dry : t) (scanty : t) (low : {v : t | 0Z <= dry && dry <= 1Z && 0Z <= scanty && scanty <= 1Z && 0Z <= v && v <= 1Z && dry + scanty + v > 0Z}) (b : text) :
    {u : unit | append (trigger_words (dry = 1Z) (scanty = 1Z) (low = 1Z)) b === triggers_say (100Z * dry + 10Z * scanty + low) b} =
  let d = dry_words () in let p = plus () in let s = scanty_words () in let i = spi_word () in
  trigger_words_def (dry = 1Z) (scanty = 1Z) (low = 1Z); triggers_say_def (100Z * dry + 10Z * scanty + low) b;
  let tail = append p (append i b) in
  join p i b; join p s b; join p s tail; join d (append p s) b; join d (append p s) tail; join (append d (append p s)) (append p i) b; join d (append p i) b; join s (append p i) b;
  spi_is b; plus_is (spi b); plus_is (append i b); scanty_is b; scanty_is tail; plus_is (append s b); plus_is (append s tail);
  dry_is b; dry_is tail; dry_is (append p (append s b)); dry_is (append p (append s tail)); none_first b

let (text_told @ total) (l : t list) (c : {c : cause | stands l (Named c) && refusal (Named c) = 0Z}) : {u : unit | cause_text c === text_of l} =
  stands_def l (Named c); refusal_def (Named c); choice_def c.is_dry; choice_def c.is_scanty; choice_def c.is_low; is_level_def c.of_vci; is_level_def c.of_mai; is_level_def c.of_sown;
  cause_text_def c; text_of_def l;
  let sown = level_word c.of_sown in let a = level_says c.of_sown [] in nothing_after sown; level_is c.of_sown [];
  first_12 44 32 97 114 101 97 32 115 111 119 110 32 sown;
  let m = level_says c.of_mai (44 :: 32 :: 97 :: 114 :: 101 :: 97 :: 32 :: 115 :: 111 :: 119 :: 110 :: 32 :: a) in level_is c.of_mai (44 :: 32 :: 97 :: 114 :: 101 :: 97 :: 32 :: 115 :: 111 :: 119 :: 110 :: 32 :: a);
  first_6 44 32 77 65 73 32 m;
  let v = level_says c.of_vci (44 :: 32 :: 77 :: 65 :: 73 :: 32 :: m) in level_is c.of_vci (44 :: 32 :: 77 :: 65 :: 73 :: 32 :: m);
  first_6 59 32 86 67 73 32 v;
  let r = 59 :: 32 :: 86 :: 67 :: 73 :: 32 :: v in
  triggers_are c.is_dry c.is_scanty c.is_low r; let t = triggers_say (100Z * c.is_dry + 10Z * c.is_scanty + c.is_low) r in
  first_2 58 32 t; class_is c.cls (58 :: 32 :: t)

(* {1 No line feed}  In front of a text without one. *)

let (quiet_1 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: b) === no_feed b} = no_feed_def (c1 :: b)
let (quiet_2 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: b); quiet_1 c2 b
let (quiet_3 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: b); quiet_2 c2 c3 b
let (quiet_4 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: b); quiet_3 c2 c3 c4 b
let (quiet_5 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (c5 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: c5 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: c5 :: b); quiet_4 c2 c3 c4 c5 b
let (quiet_6 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (c5 : {c : int | Stdlib.( <> ) c 10}) (c6 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: b); quiet_5 c2 c3 c4 c5 c6 b
let (quiet_7 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (c5 : {c : int | Stdlib.( <> ) c 10}) (c6 : {c : int | Stdlib.( <> ) c 10}) (c7 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: b); quiet_6 c2 c3 c4 c5 c6 c7 b
let (quiet_8 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (c5 : {c : int | Stdlib.( <> ) c 10}) (c6 : {c : int | Stdlib.( <> ) c 10}) (c7 : {c : int | Stdlib.( <> ) c 10}) (c8 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: b); quiet_7 c2 c3 c4 c5 c6 c7 c8 b
let (quiet_9 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (c5 : {c : int | Stdlib.( <> ) c 10}) (c6 : {c : int | Stdlib.( <> ) c 10}) (c7 : {c : int | Stdlib.( <> ) c 10}) (c8 : {c : int | Stdlib.( <> ) c 10}) (c9 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: b); quiet_8 c2 c3 c4 c5 c6 c7 c8 c9 b
let (quiet_10 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (c5 : {c : int | Stdlib.( <> ) c 10}) (c6 : {c : int | Stdlib.( <> ) c 10}) (c7 : {c : int | Stdlib.( <> ) c 10}) (c8 : {c : int | Stdlib.( <> ) c 10}) (c9 : {c : int | Stdlib.( <> ) c 10}) (c10 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: b); quiet_9 c2 c3 c4 c5 c6 c7 c8 c9 c10 b
let (quiet_11 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (c5 : {c : int | Stdlib.( <> ) c 10}) (c6 : {c : int | Stdlib.( <> ) c 10}) (c7 : {c : int | Stdlib.( <> ) c 10}) (c8 : {c : int | Stdlib.( <> ) c 10}) (c9 : {c : int | Stdlib.( <> ) c 10}) (c10 : {c : int | Stdlib.( <> ) c 10}) (c11 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: b); quiet_10 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 b
let (quiet_12 @ total) (c1 : {c : int | Stdlib.( <> ) c 10}) (c2 : {c : int | Stdlib.( <> ) c 10}) (c3 : {c : int | Stdlib.( <> ) c 10}) (c4 : {c : int | Stdlib.( <> ) c 10}) (c5 : {c : int | Stdlib.( <> ) c 10}) (c6 : {c : int | Stdlib.( <> ) c 10}) (c7 : {c : int | Stdlib.( <> ) c 10}) (c8 : {c : int | Stdlib.( <> ) c 10}) (c9 : {c : int | Stdlib.( <> ) c 10}) (c10 : {c : int | Stdlib.( <> ) c 10}) (c11 : {c : int | Stdlib.( <> ) c 10}) (c12 : {c : int | Stdlib.( <> ) c 10}) (b : text) : {u : unit | no_feed (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: c12 :: b) === no_feed b} = no_feed_def (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: c12 :: b); quiet_11 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 b
let (quiet_level @ total) (v : t) (b : text) : {u : unit | no_feed (level_says v b) === no_feed b} =
  level_says_def v b; normal_def b; moderate_def b; severe_def b; quiet_6 110 111 114 109 97 108 b; quiet_8 109 111 100 101 114 97 116 101 b; quiet_6 115 101 118 101 114 101 b
let (quiet_dry @ total) (b : text) : {u : unit | no_feed (dry_spell b) === no_feed b} = dry_spell_def b; quiet_9 100 114 121 32 115 112 101 108 108 b
let (quiet_scanty @ total) (b : text) : {u : unit | no_feed (scanty_rain b) === no_feed b} = scanty_rain_def b; quiet_11 115 99 97 110 116 121 32 114 97 105 110 b
let (quiet_spi @ total) (b : text) : {u : unit | no_feed (spi b) === no_feed b} = spi_def b; quiet_3 83 80 73 b
let (quiet_and @ total) (b : text) : {u : unit | no_feed (and_also b) === no_feed b} = and_also_def b; quiet_3 32 43 32 b
let (quiet_triggers @ total) (digits : t) (b : text) : {u : unit | no_feed (triggers_say digits b) === no_feed b} =
  triggers_say_def digits b; let i = and_also (spi b) in let s = and_also (scanty_rain b) in let j = and_also (scanty_rain i) in
  quiet_spi b; quiet_and (spi b); quiet_scanty b; quiet_scanty i; quiet_and (scanty_rain b); quiet_and (scanty_rain i); quiet_dry b; quiet_dry i; quiet_dry s; quiet_dry j
let (quiet @ total) (l : t list) : {u : unit | no_feed (text_of l)} =
  text_of_def l; no_feed_def [];
  let a = level_says (number_at l 7Z) [] in quiet_level (number_at l 7Z) []; quiet_12 44 32 97 114 101 97 32 115 111 119 110 32 a;
  let b = 44 :: 32 :: 97 :: 114 :: 101 :: 97 :: 32 :: 115 :: 111 :: 119 :: 110 :: 32 :: a in let m = level_says (number_at l 6Z) b in quiet_level (number_at l 6Z) b; quiet_6 44 32 77 65 73 32 m;
  let c = 44 :: 32 :: 77 :: 65 :: 73 :: 32 :: m in let v = level_says (number_at l 5Z) c in quiet_level (number_at l 5Z) c; quiet_6 59 32 86 67 73 32 v;
  let r = 59 :: 32 :: 86 :: 67 :: 73 :: 32 :: v in let d = 100Z * number_at l 2Z + 10Z * number_at l 3Z + number_at l 4Z in let t = triggers_say d r in quiet_triggers d r; quiet_2 58 32 t;
  let z = 58 :: 32 :: t in mild_def z; moderate_def z; severe_def z; quiet_4 109 105 108 100 z; quiet_8 109 111 100 101 114 97 116 101 z; quiet_6 115 101 118 101 114 101 z
