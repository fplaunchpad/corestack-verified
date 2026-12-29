(* What a word of a line can be. Definition, and shared by both statements.

   [Word None] is the mark M, [Word (Some v)] a whole number, and [Odd] anything else. A value is a [t option] everywhere: None is the mark, so no number can be
   taken for it. *)
open Bigint

type word = Word of t option | Odd
