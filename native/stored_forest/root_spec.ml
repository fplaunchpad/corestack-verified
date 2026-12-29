(* Feature 0 of rule_8.md against a limit, without a root. [red] is B4, [near] is B5, and [limit] is in billionths. Definition, and also the code.
   With s = 2 near + 1 - 2 limit / 10^9 the feature is at most the limit exactly when s <= 0 or s^2 <= (2 near - 1)^2 + 8 red. Both sides are held in whole
   numbers, s in billionths. lean/Root.lean has the same text, and proves it against the real root. *)
open Bigint

let[@def] root_at_most (red : t) (near : t) (limit : t) : bool =
  let s = (2Z * near + 1Z) * 1_000_000_000Z - 2Z * limit in s <= 0Z || s * s <= ((2Z * near - 1Z) * (2Z * near - 1Z) + 8Z * red) * 1_000_000_000_000_000_000Z
