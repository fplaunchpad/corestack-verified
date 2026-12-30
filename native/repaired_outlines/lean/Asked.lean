import Words

/-! What is proved about the four conditions of section 6 of the rule. `Edge_plain.x`, `Shape_spec.x` and the like are the words of edge_plain.ml and of the
files on which it rests, written in Lean by translate.py. The conditions say of a list of edges what the laws of edge_laws.ml say of `Edge_spec.repaired fill o`,
but condition 1 is asked less often here: only at the points that are on no edge of the outline and on no edge of the list. A location stands for the
point (x_ / n_, y_ / n_), and `right` says that n_ is above 0. -/

/-- The point is on an edge of the outline that is repaired. -/
def Asked.on_outline (o : Shape_spec.outline) (w : Edge_plain.location) : Bool := Shape_spec.on_one (Shape_spec.all_edges (Shape_spec.outline_times w.n_ o)) w.x_ w.y_

/-- 1. The edges turn once around each point of the shape, and not at all around the others. -/
def Asked.turns_told (fill : Shape_spec.fill) (o : Shape_spec.outline) (l : List Edge_spec.arrow) : Prop :=
  ∀ w : Edge_plain.location, w.right → Asked.on_outline o w = false → Edge_plain.have_point l w = 0 → Edge_plain.turns_at l w = Edge_plain.counted_if (Edge_plain.is_in_shape fill o w)

/-- 2. At each point as many begin as end. -/
def Asked.begin_and_end (l : List Edge_spec.arrow) : Prop := ∀ w : Edge_plain.location, w.right → Edge_plain.begin_at l w = Edge_plain.end_at l w

/-- 3. A point of two edges is an end of both. -/
def Asked.two_apart (l : List Edge_spec.arrow) : Prop :=
  ∀ w : Edge_plain.location, w.right → ∀ i j a b, i ≠ j → Edge_plain.edge_at l i = some a → Edge_plain.edge_at l j = some b → Edge_plain.has_point a w → Edge_plain.has_point b w →
    (Edge_plain.begins_at a w || Edge_plain.ends_at a w) && (Edge_plain.begins_at b w || Edge_plain.ends_at b w)

/-- 3. No edge begins where it ends. -/
def Asked.has_length (l : List Edge_spec.arrow) : Prop :=
  ∀ w : Edge_plain.location, w.right → ∀ i a, Edge_plain.edge_at l i = some a → ¬ (Edge_plain.begins_at a w && Edge_plain.ends_at a w)

/-- 4. Where one edge ends and one begins, they are not in one line. -/
def Asked.bent (l : List Edge_spec.arrow) : Prop :=
  ∀ w : Edge_plain.location, w.right → ∀ i j a b, Edge_plain.edge_at l i = some a → Edge_plain.edge_at l j = some b → Edge_plain.ends_at a w → Edge_plain.begins_at b w →
    Edge_plain.begin_at l w = 1 → Edge_plain.end_at l w = 1 → ¬ Edge_plain.one_direction a b

/-- The four conditions. -/
def Asked.meets (fill : Shape_spec.fill) (o : Shape_spec.outline) (l : List Edge_spec.arrow) : Prop :=
  Asked.turns_told fill o l ∧ Asked.begin_and_end l ∧ Asked.two_apart l ∧ Asked.has_length l ∧ Asked.bent l

/-- The two edges begin at one point and end at one point. Their fractions can be written in two ways. -/
def Asked.same_edge (a b : Edge_spec.arrow) : Prop := Edge_plain.begins_at a (Edge_plain.spot_of b.from_) ∧ Edge_plain.ends_at a (Edge_plain.spot_of b.to_)

/-- Each edge of one list is in the other. -/
def Asked.same_edges (k l : List Edge_spec.arrow) : Prop := (∀ a ∈ k, ∃ b ∈ l, Asked.same_edge a b) ∧ (∀ b ∈ l, ∃ a ∈ k, Asked.same_edge a b)

/-- Lowest terms and the order, as the program gives the edges out. -/
def Asked.written (l : List Edge_spec.arrow) : Prop := Edge_plain.all_lowest l ∧ Edge_plain.all_in_order l

/-! ## The results -/

/-- **The four conditions leave one set of edges.** -/
def Asked.one_set : Prop := ∀ fill o k l, Asked.meets fill o k → Asked.meets fill o l → Asked.same_edges k l

/-- **In lowest terms and in order they leave one list.** -/
def Asked.one_list : Prop := ∀ fill o k l, Asked.meets fill o k → Asked.meets fill o l → Asked.written k → Asked.written l → k = l

/-- **A list with an edge is that of an outline with a point inside that is on none of its sides.** Near a point that is on no
side all points are inside or none is, so such an outline has an area. That last step is not proved here. -/
def Asked.point_inside : Prop := ∀ fill o l, Asked.meets fill o l → l ≠ [] → ∃ w : Edge_plain.location, w.right ∧ Asked.on_outline o w = false ∧ Edge_plain.is_in_shape fill o w = true

/-! ## The conditions can be met, and each is needed -/

/-- An edge from (a, b) to (c, d). -/
def Asked.edge (a b c d : Int) : Edge_spec.arrow := ⟨⟨⟨a, 1⟩, ⟨b, 1⟩⟩, ⟨⟨c, 1⟩, ⟨d, 1⟩⟩⟩

/-- A square of 3 by 3 with a hole of 1 by 1 in it, for each of the three ways to say which points a shape has. -/
def Asked.with_hole : Shape_spec.outline := [[[⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 3⟩, ⟨0, 3⟩], [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 2⟩]]]
def Asked.hole_edges : List Edge_spec.arrow := [Asked.edge 0 0 3 0, Asked.edge 3 0 3 3, Asked.edge 1 1 1 2, Asked.edge 2 1 1 1, Asked.edge 1 2 2 2, Asked.edge 2 2 2 1,
  Asked.edge 0 3 0 0, Asked.edge 3 3 0 3]
def Asked.hole_meets : Prop := ∀ fill, Asked.meets fill Asked.with_hole Asked.hole_edges ∧ Asked.written Asked.hole_edges

/-- A figure of eight: one ring that crosses itself at (1, 1). -/
def Asked.eight : Shape_spec.outline := [[[⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩]]]
def Asked.eight_edges : List Edge_spec.arrow := [Asked.edge 0 0 1 1, Asked.edge 2 0 2 2, Asked.edge 1 1 2 0, Asked.edge 1 1 0 2, Asked.edge 0 2 0 0, Asked.edge 2 2 1 1]
def Asked.eight_meets : Prop := Asked.meets .Odd Asked.eight Asked.eight_edges ∧ Asked.written Asked.eight_edges

/-- A square of 2 by 2, and an outline with nothing in it. -/
def Asked.square : Shape_spec.outline := [[[⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]]]
def Asked.square_edges : List Edge_spec.arrow := [Asked.edge 0 0 2 0, Asked.edge 2 0 2 2, Asked.edge 0 2 0 0, Asked.edge 2 2 0 2]
def Asked.square_meets : Prop := Asked.meets .Odd Asked.square Asked.square_edges ∧ Asked.written Asked.square_edges
def Asked.nothing_meets : Prop := Asked.meets .Odd [] [] ∧ Asked.written []

/-- Without condition 1: no edge at all for the square. -/
def Asked.needs_turns : Prop := ∃ l, Asked.begin_and_end l ∧ Asked.two_apart l ∧ Asked.has_length l ∧ Asked.bent l ∧ Asked.written l ∧ ¬ Asked.same_edges Asked.square_edges l
/-- Without condition 2: the square without its level edges. -/
def Asked.needs_ends : Prop :=
  ∃ l, Asked.turns_told .Odd Asked.square l ∧ Asked.two_apart l ∧ Asked.has_length l ∧ Asked.bent l ∧ Asked.written l ∧ ¬ Asked.same_edges Asked.square_edges l
/-- Without the first half of condition 3: for the outline with nothing in it, an edge there and back, twice. -/
def Asked.needs_apart : Prop := ∃ l, Asked.turns_told .Odd [] l ∧ Asked.begin_and_end l ∧ Asked.has_length l ∧ Asked.bent l ∧ Asked.written l ∧ ¬ Asked.same_edges [] l
/-- Without the second half of condition 3: for the same outline, two edges of length 0 at one point. -/
def Asked.needs_length : Prop := ∃ l, Asked.turns_told .Odd [] l ∧ Asked.begin_and_end l ∧ Asked.two_apart l ∧ Asked.bent l ∧ Asked.written l ∧ ¬ Asked.same_edges [] l
/-- Without condition 4: a corner of the square in the middle of a side. -/
def Asked.needs_bent : Prop :=
  ∃ l, Asked.turns_told .Odd Asked.square l ∧ Asked.begin_and_end l ∧ Asked.two_apart l ∧ Asked.has_length l ∧ Asked.written l ∧ ¬ Asked.same_edges Asked.square_edges l
