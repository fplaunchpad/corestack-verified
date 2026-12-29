import Asked
import Sphere

/-! The statements of Asked.lean are proved. Look.lean looks at each of these in the compiled files. -/
theorem Results.whole_range : Asked.whole_range := @Places.whole_range
theorem Results.found_sure : Asked.found_sure := fun _ _ _ _ p q _ f s => Places.found_sure p q f s
theorem Results.found_close : Asked.found_close := fun _ _ _ _ p q _ f s => Places.found_close p q f s
theorem Results.found_one : Asked.found_one := @Places.found_one
theorem Results.found_low : Asked.found_low := fun _ _ _ _ p q _ f => Places.found_low p q f
theorem Results.nearest_right : Asked.nearest_right := fun _ _ u v m n ⟨p, q, f, l, s⟩ =>
  Places.nearest_right p (fun _ => u) (fun _ => v) (fun _ => m) (fun _ => q) (fun _ => f) n (fun _ => l) (fun _ e => s.resolve_left (not_not.2 e)) ()
theorem Results.step_grows : Asked.step_grows := fun _ _ =>
  or_iff_not_imp_left.2 fun h => (not_not.1 h).elim fun a b => Places.step_grows a b.1 b.2
