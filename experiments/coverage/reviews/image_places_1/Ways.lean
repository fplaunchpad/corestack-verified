import Results

/-! The two bounds of the place in Asked.lean are those that the second statement in Vox uses. -/
theorem Ways.low (p : Pet.Vox.Site) : Asked.low_way p = Pet.Vox.low_way p := rfl
theorem Ways.high (p : Pet.Vox.Site) : Asked.high_way p = Pet.Vox.high_way p := rfl
#print axioms Ways.low
