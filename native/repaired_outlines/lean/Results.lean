import Asked
import Examples

/-! The statements of Asked.lean are proved. Look.lean looks at each of these in the compiled files. -/
theorem Results.one_set : Asked.one_set := Same.one_set
theorem Results.one_list : Asked.one_list := Same.one_list
theorem Results.point_inside : Asked.point_inside := Examples.point_inside
theorem Results.hole_meets : Asked.hole_meets := Examples.hole_meets
theorem Results.eight_meets : Asked.eight_meets := Examples.eight_meets
theorem Results.square_meets : Asked.square_meets := Examples.square_meets
theorem Results.nothing_meets : Asked.nothing_meets := Examples.nothing_meets
theorem Results.needs_turns : Asked.needs_turns := Examples.needs_turns
theorem Results.needs_ends : Asked.needs_ends := Examples.needs_ends
theorem Results.needs_apart : Asked.needs_apart := Examples.needs_apart
theorem Results.needs_length : Asked.needs_length := Examples.needs_length
theorem Results.needs_bent : Asked.needs_bent := Examples.needs_bent
