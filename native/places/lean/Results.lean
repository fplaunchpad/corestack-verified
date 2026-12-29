import Asked
import Sphere

/-! The statements of Asked.lean are proved. Look.lean looks at each of these in the compiled files. -/
theorem Results.whole_range : Asked.whole_range := @Places.whole_range
theorem Results.found_sure : Asked.found_sure := fun _ _ _ _ p q _ f s => Places.found_sure p q f s
theorem Results.found_close : Asked.found_close := fun _ _ _ _ p q _ f s => Places.found_close p q f s
theorem Results.found_one : Asked.found_one := @Places.found_one
theorem Results.found_low : Asked.found_low := fun _ _ _ _ p q _ f => Places.found_low p q f
theorem Results.nearest_right : Asked.nearest_right := @Places.nearest_right
theorem Results.step_grows : Asked.step_grows := @Places.step_grows
