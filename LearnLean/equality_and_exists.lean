namespace EqualityAndExists -- avoid auto-import in number_theory.lean
def divides (x y : Nat) : Prop :=
  ∃ k, k*x = y

theorem divides_trans (h1 : divides x y) (h2 : divides y z) : divides x z :=
  let ⟨k1, d1⟩ := h1
  let ⟨k2, d2⟩ := h2
  have d3 : k2 * (k1 * x) = k2 * y := congrArg (fun a => k2 * a) d1
  have h4 : k2 * (k1 * x) = z := Eq.trans d3 d2
  have h5 : (k2 * k1) * x = k2 * (k1 * x) := Nat.mul_assoc k2 k1 x
  have h6 : (k2 * k1) * x = z := Eq.trans h5 h4
  ⟨k2 * k1, h6⟩

theorem divides_mul (x : Nat) (k : Nat) : divides x (k*x) :=
  ⟨k, Eq.refl (k * x)⟩

instance : Trans divides divides divides where
  trans := divides_trans

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  calc
    divides x y := h₁
    _ = z := h₂
    divides _ (2 * z) := divides_mul z 2

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  have h3 : divides x z := (Eq.to_iff (congrArg (fun a => divides x a) h₂)).mp h₁
  show divides x (2 * z) from divides_trans h3 (divides_mul z 2)

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  have h3 : divides x z := h₂ ▸ h₁
  show divides x (2 * z) from divides_trans h3 (divides_mul z 2)

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) := by
  simp [← h₂]
  apply divides_trans h₁
  exact divides_mul y 2

def IsEven (a : Nat) := ∃ b, a = 2 * b

theorem even_plus_even (h1 : IsEven a) (h2 : IsEven b) : IsEven (a + b) :=
  let ⟨b1, hb1⟩ := h1
  let ⟨b2, hb2⟩ := h2
  have h3 : a + b = 2 * b1 + 2 * b2 := by simp [← hb1, ← hb2]
  have h4 : 2 * (b1 + b2) = 2 * b1 + 2 * b2 := Nat.mul_add 2 b1 b2
  have h5 : a + b = 2 * (b1 + b2) := Eq.trans h3 (Eq.symm h4)
  ⟨b1 + b2, h5⟩

example (h1 : IsEven a) (h2 : IsEven b) : IsEven (a + b) :=
  let ⟨b1, hb1⟩ := h1
  let ⟨b2, hb2⟩ := h2
  ⟨b1 + b2, by rw [Nat.mul_add 2 b1 b2, ← hb1, ← hb2]⟩

open Classical
variable (p : α → Prop)

-- Using the law of excluded middle
example (h : ¬ ∀ x, ¬ p x) : ∃ x, p x :=
  (em (∃ x, p x)).elim
    (fun ifTrue => ifTrue)
    (fun ifFalse =>
      have h1 : ∀ x, ¬ p x :=
        (fun someX => (em (p someX)).elim
          (fun pXTrue => False.elim (ifFalse ⟨someX, pXTrue⟩))
          (fun pXFalse => pXFalse))
      False.elim (h h1))

-- Trying to use contradiction
example (h : ¬ ∀ x, ¬ p x) : ∃ x, p x :=
  byContradiction (fun ifFalse =>
      have h1 : ∀ x, ¬ p x :=
        (fun someX => (em (p someX)).elim
          (fun pXTrue => False.elim (ifFalse ⟨someX, pXTrue⟩))
          (fun pXFalse => pXFalse))
      False.elim (h h1))

-- Trying to use MORE contradiction
example (h : ¬ ∀ x, ¬ p x) : ∃ x, p x :=
  byContradiction (fun ifFalse =>
      have h1 : ∀ x, ¬ p x :=
        (fun someX => byContradiction (fun notNotPX =>
          have h2 : p someX := not_not.mp notNotPX
          ifFalse ⟨someX, h2⟩))
      False.elim (h h1))

-- The above was way too complicated
example (h : ¬ ∀ x, ¬ p x) : ∃ x, p x :=
  byContradiction (fun ifFalse =>
      have h1 : ∀ x, ¬ p x :=
        (fun someX => (fun px =>
          ifFalse ⟨someX, px⟩))
      False.elim (h h1))

-- Just reminding myself how to do this
example (r : α → α) (h1 : x = y) (h2 : p (r x)) : p (r y) :=
  h1 ▸ h2

example (r : α → α) (h1 : x = y) (h2 : p (r x)) : p (r y) :=
  have : (r x) = (r y) := congrArg r h1
  Eq.subst this h2

example (r : α → α) (h1 : x = y) (h2 : p (r x)) : p (r y) :=
  have : (r x) = (r y) := congrArg r h1
  have : (p (r x)) = (p (r y)) := congrArg p this
  Eq.mp this h2 -- cast h2 from one (p (r x)) to (p (r y))

example (r : α → α) (h1 : x = y) (h2 : p (r x)) : p (r y) :=
  @Eq.subst α (fun (z) => p (r z)) x y h1 h2

example (r : α → α) (h1 : x = y) (h2 : p (r x)) : p (r y) :=
  Eq.subst (motive := (fun (z) => p (r z))) h1 h2
end EqualityAndExists
