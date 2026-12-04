theorem and_commutative (p q : Prop) : p ∧ q → q ∧ p := by
  intro x
  exact And.intro x.right x.left
