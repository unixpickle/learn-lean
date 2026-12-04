def Divides (a : Nat) (b : Nat) : Prop :=
  ∃ x : Nat, (x ≤ b) ∧ a * x = b

instance (a b : Nat) : Decidable (Divides a b) := by
  unfold Divides
  infer_instance

theorem zero_divides_only_zero (a : Nat) (h : Divides 0 a) : a = 0 := by
  let ⟨x, hx⟩ := h
  have : 0 * x = a := hx.right
  apply Eq.symm
  omega

theorem everything_divides_zero (a : Nat) : Divides a 0 := by
  constructor
  let x : Nat := 0
  have h1 : x ≤ 0 := by trivial
  have h2 : a * x = 0 := by omega
  exact ⟨h1, h2⟩

theorem divides_trans {a b c : Nat} (h1 : Divides a b) (h2 : Divides b c) : (Divides a c) := by
  -- The difficult part here is actually proving (x <= b) in divides definition
  by_cases aZero : (a = 0)
  · have bZero : b = 0 := (zero_divides_only_zero b) (aZero ▸ h1)
    have cZero : c = 0 := (zero_divides_only_zero c) (bZero ▸ h2)
    simp [cZero]
    apply everything_divides_zero a
  · by_cases bZero : (b = 0)
    · have cZero : c = 0 := (zero_divides_only_zero c) (bZero ▸ h2)
      simp [cZero]
      apply everything_divides_zero a
    · let ⟨k1, ha⟩ := h1
      let ⟨k2, hb⟩ := h2
      have h3 : b * k2 = c := hb.right
      rw [← ha.right, Nat.mul_assoc] at h3 -- a * (k1 * k2) = c

      -- Prove the lt constraint
      have : a * (k1 * k2) ≤ c := by omega
      cases a with
      | zero => contradiction
      | succ aMin1 =>
        have hBound : (aMin1 + 1) * (k1 * k2) ≤ c := by assumption
        rw [(Nat.add_mul aMin1 1 (k1 * k2))] at hBound -- distribute
        have hLt : (k1 * k2) ≤ c := by omega
        exact ⟨k1 * k2, ⟨hLt, h3⟩⟩

def Prime (n : Nat) : Prop :=
  n > 1 ∧ (∀ x : Nat, (1 < x ∧ x < n) → ¬ Divides x n)

def Composite (n : Nat) : Prop := (n > 1) ∧ (¬ Prime n)

def SmallestDivisor (x : Nat) (n : Nat) : Prop :=
  (x > 1) ∧ (Divides x n) ∧ (∀ y : Nat, (y > 1) ∧ (Divides y n) → y ≥ x)

theorem exists_smallest_divisor_recursive
    (n : Nat)
    (x : Nat)
    (h1 : n > 1)
    (h2 : x > 1)
    (h3 : Divides x n)
    : ∃ y : Nat, SmallestDivisor y n := by
  by_cases hasLower : ∃ y : Nat, (y > 1) ∧ (y < x) ∧ Divides y n
  · let ⟨_, _, _, _⟩ := hasLower -- expand into context for recursive args
    apply exists_smallest_divisor_recursive
    repeat assumption
  · apply Exists.intro x
    apply And.intro h2
    apply And.intro h3
    -- We now must show: ∀ (y : Nat), y > 1 ∧ Divides y n → y ≥ x
    intro y ⟨(_ : y > 1), (_ : Divides y n)⟩
    apply Nat.ge_of_not_lt -- goal becomes ¬ (y < x)
    intro (yLtX : y < x)
    apply hasLower (Exists.intro y ⟨‹y > 1›, yLtX, ‹Divides y n›⟩)

-- I don't know how to do induction yet, and I think I need it here.
theorem exists_smallest_divisor (n : Nat) (h : n > 1) : ∃ x : Nat, SmallestDivisor x n :=
  have h1 : Divides n n := ⟨1, by omega⟩
  exists_smallest_divisor_recursive n n h h h1

theorem not_all_then_exists {α: Type} {p q : α → Prop} (h : ¬ (∀ x : α, p x → ¬ q x)) : ∃ x : α, p x ∧ q x := by
  apply Classical.byContradiction
  intros
  apply h
  intro x hp
  by_cases q x
  have : (∃ x : α, p x ∧ q x) := ⟨x, ⟨hp, ‹q x›⟩⟩
  contradiction
  trivial -- This is the (¬ q x) case

-- Every composite number has some divisor
theorem composite_has_divisor (n : Nat) (h : Composite n) : ∃ x : Nat, (x > 1 ∧ x < n) ∧ (Divides x n) := by
  unfold Composite at h
  cases h
  have h1 : ¬ (∀ x : Nat, (1 < x ∧ x < n) → ¬ Divides x n) :=
    fun (fall) => ‹¬ Prime n› ⟨‹n > 1›, fall⟩
  exact not_all_then_exists h1

-- My first implementation attempt
example (x : Nat) (n : Nat) (h1 : SmallestDivisor x n) : Prime x := by
  apply Classical.byContradiction
  intros
  have xComp : Composite x := ⟨h1.left, ‹¬ Prime x›⟩
  let ⟨factor, proof⟩ := composite_has_divisor x xComp
  cases proof.left -- Get factor > 1 and factor < x into the context
  cases proof -- Get Divides x n and the for all statement into context
  let ⟨_, h2⟩  := h1.right
  have : Divides factor n := divides_trans ‹Divides factor x› ‹Divides x n›
  have : factor ≥ x := (h2 factor) ⟨‹factor > 1›, ‹Divides factor n›⟩
  have : ¬ (factor < x) := by omega
  contradiction

theorem smallest_divisor_is_prime (x : Nat) (n : Nat) (h : SmallestDivisor x n) : Prime x := by
  constructor
  · show x > 1
    exact h.left
  · intro z zBound
    cases zBound -- expand bounds of y to use more easily
    -- We are proving (¬Divides z x), i.e. we are a function
    -- that proves False from (Divides z x).
    intro (h1 : Divides z x)
    have : Divides z n := divides_trans h1 h.right.left
    have : ¬ (z < x) := by
      apply Nat.not_lt_of_ge
      apply (show ∀ (y : Nat), y > 1 ∧ Divides y n → y ≥ x from h.right.right)
      constructor
      repeat assumption
    contradiction
