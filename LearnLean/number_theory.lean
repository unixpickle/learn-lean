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

theorem composite_has_prime_divisor (n : Nat) (h : Composite n) : ∃ p : Nat, (Prime p) ∧ Divides p n := by
  let ⟨p, hp⟩ := exists_smallest_divisor n h.left
  have : Prime p := smallest_divisor_is_prime p n hp
  exact ⟨p, by assumption, hp.right.left⟩

theorem composite_has_prime_coeff
    (n : Nat)
    (h : Composite n)
    : ∃ x : (Nat × Nat), (x.1 * x.2 = n) ∧ Prime x.1 ∧ x.2 < n := by
  let ⟨p, pPrime, pDivides⟩ := composite_has_prime_divisor n h
  let ⟨k, hk⟩ := pDivides
  apply Exists.intro (p, k)
  constructor
  exact hk.right
  constructor
  exact pPrime
  -- Now we must prove that k < n, which was the hardest part for me
  have : k ≤ n := hk.left
  have : k ≠ n := by
    by_cases (k = n)
    · have : p * n = n := ‹k = n› ▸ hk.right
      have heq : p * n = 1 * n := by omega
      have : n > 1 := h.left
      have : 0 < n := by omega
      have hP1 : p = 1 := Nat.mul_right_cancel this heq
      have hP2 : p > 1 := pPrime.left
      have : (1 > 1) := hP1 ▸ hP2
      contradiction
    · trivial
  omega

theorem singleton_proof {t : Type} {p : t → Prop} (x : t) (h : p x) : (∀ y ∈ [x], p y) := by
  intro member membership
  have : member = x := List.mem_singleton.mp membership
  exact this ▸ h

theorem concat_proof
    {t : Type}
    {p : t → Prop}
    (l1 : List t)
    (h1 : ∀ y ∈ l1, p y)
    (l2 : List t)
    (h2 : ∀ y ∈ l2, p y)
    : (∀ y ∈ l1 ++ l2, p y) := by
  intro member membership
  cases (List.mem_append.mp membership)
  · exact h1 member ‹member ∈ l1›
  · exact h2 member ‹member ∈ l2›

-- This simple arithmetic fact was surprisingly annoying.
theorem composite_div_prime_has_other_factor
    {n : Nat}
    (hn : Composite n)
    {p : Nat}
    (hp : Prime p)
    {r : Nat}
    (hr : p * r = n)
    : r > 1 := by
  have : n > 1 := hn.left
  have : p * r = n := by assumption
  have : r ≠ 0 := by
    by_cases h : (r = 0)
    · have : p * 0 = n := h ▸ by assumption
      have : n = 0 := by omega
      have : n ≠ 0 := by omega
      contradiction
    · trivial
  have : r ≠ 1 := by
    by_cases r1 : (r = 1)
    · have : p * 1 = n := r1 ▸ by assumption
      have : p = n := by omega
      have : Prime n := this ▸ hp
      have : ¬ Prime n := hn.right
      contradiction
    · trivial
  omega

theorem composite_has_prime_decomp
    (n : Nat)
    (h : Composite n)
    : ∃ ps : List Nat, (ps.prod = n) ∧ (∀ p ∈ ps, Prime p) := by
  let ⟨(p, r), hEq, hPrime, hLt⟩ := composite_has_prime_coeff n h
  let pList : List Nat := [p]
  have pProd : pList.prod = p := List.prod_singleton
  have pAllPrimes : ∀ p ∈ pList, Prime p := singleton_proof p hPrime
  by_cases Prime r
  · let rList : List Nat := [r]
    let rProd : rList.prod = r := List.prod_singleton
    let rAllPrimes : ∀ p ∈ rList, Prime p := singleton_proof r (by assumption)
    let pair : List Nat := pList ++ rList
    have pairPrime : ∀ p ∈ pair, Prime p := concat_proof pList pAllPrimes rList rAllPrimes
    have : pair.prod = pList.prod * rList.prod := List.prod_append
    have : pair.prod = p * r := rProd ▸ (pProd ▸ this)
    have : pair.prod = n := hEq ▸ this
    exact ⟨pair, this, pairPrime⟩
  · have rG1 : r > 1 := composite_div_prime_has_other_factor h hPrime hEq
    let ⟨rList, rProd, rAllPrimes⟩ := composite_has_prime_decomp r ⟨rG1, ‹¬ Prime r›⟩
    let pair : List Nat := pList ++ rList
    -- TODO: cleanup all this duplicate code
    have pairPrime : ∀ p ∈ pair, Prime p := concat_proof pList pAllPrimes rList rAllPrimes
    have : pair.prod = pList.prod * rList.prod := List.prod_append
    have : pair.prod = p * r := rProd ▸ (pProd ▸ this)
    have : pair.prod = n := hEq ▸ this
    exact ⟨pair, this, pairPrime⟩
