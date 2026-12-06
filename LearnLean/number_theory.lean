def Divides (a : Nat) (b : Nat) : Prop :=
  -- The x ≤ b was a relic of me trying to make Divides decidable,
  -- and it makes future proofs harder, but I guess I'll keep it just
  -- to force myself to work harder and learn more.
  ∃ x : Nat, (x ≤ b) ∧ a * x = b

def Prime (n : Nat) : Prop :=
  n > 1 ∧ (∀ x : Nat, (1 < x ∧ x < n) → ¬ Divides x n)

def Composite (n : Nat) : Prop := (n > 1) ∧ (¬ Prime n)

def SmallestDivisor (x : Nat) (n : Nat) : Prop :=
  (x > 1) ∧ (Divides x n) ∧ (∀ y : Nat, (y > 1) ∧ (Divides y n) → y ≥ x)

theorem residual_division_recursive (a : Nat) (b : Nat) (d : Nat) (r : Nat) (h1 : b > 0) (h2 : d*b + r = a)
    : ∃ (d' : Nat) (r' : Nat), (r' < b) ∧ (d' * b + r' = a) := by
  by_cases r < b
  · exact ⟨d, r, ‹r < b›, h2⟩
  · let d' := d + 1
    let r' := r - b
    have : r' < r := by
      unfold r'
      omega
    have : d' * b + r' = a := by
      simp [d', r']
      rw [Nat.add_mul]
      omega
    exact residual_division_recursive a b d' r' (by omega) this
termination_by r

theorem residual_division (a : Nat) (b : Nat) (h : b > 0) : ∃ (d : Nat) (r : Nat), (r < b) ∧ (d*b + r = a) := by
  let r := a
  let d := 0
  have : d*b + r = a := by simp [r, d]
  exact residual_division_recursive a b d r h this

namespace Bezout

  -- A minimal integer linear combination of two natural numbers.
  -- The rhs is the GCD of the two numbers.
  structure Bezout : Type where
    x : Nat
    y : Nat
    a : Int
    b : Int
    nonzero : x > 0 ∧ y > 0
    positive : a*x + b*y > 0
    minimal : ∀ (a' : Int) (b' : Int), a'*x + b'*y > 0 → a*x + b*y ≤ a'*x + b'*y

  def rhs (bz : Bezout) : Nat := Int.toNat (bz.a * bz.x + bz.b*bz.y)

  theorem rhs_equals_expr (bz : Bezout) : (rhs bz) = (bz.a * bz.x + bz.b*bz.y) := by
    let x := bz.a*bz.x + bz.b*bz.y
    have : (x > 0) := bz.positive
    have hPos : (0 ≤ x) := by omega
    have h : ((Int.toNat x) : Int) = x := Int.toNat_of_nonneg (a := x) hPos
    unfold rhs
    rw [h]

  theorem rhs_positive (bz : Bezout) : (rhs bz) > 0 := by
    unfold rhs
    simp
    have _ := bz.positive
    omega

  theorem rhs_lt_x (bz : Bezout) : (rhs bz) ≤ bz.x := by
    let d := bz.a * bz.x + bz.b*bz.y
    have : d ≤ bz.x := by
      by_cases (d ≤ bz.x)
      · trivial
      · cases bz.nonzero
        have : 1*bz.x + 0*bz.y > 0 := by omega
        have : bz.a * bz.x + bz.b * bz.y ≤ 1 * bz.x + 0 * bz.y := (bz.minimal 1 0 (by omega))
        have : bz.a * bz.x + bz.b * bz.y ≤ 1 * bz.x := by omega
        have : d ≤ bz.x := by omega
        contradiction
    apply Int.ofNat_le.mp
    rw [rhs_equals_expr bz]
    assumption

  theorem rhs_divides_x (bz : Bezout) : Divides (rhs bz) bz.x := by
    let d := rhs bz
    let ⟨q, r, hLt, hEq⟩ := residual_division bz.x d (rhs_positive bz)
    have hEq : ((q : Int) * (d : Int)) + (r : Int) = (bz.x : Int) := by omega
    rw [rhs_equals_expr bz] at hEq

    -- This algebra is very overly verbose. The goal is to get to a point where
    -- r is a linear combination of bz.x and bz.y.
    rw [Int.mul_add q (bz.a*bz.x) (bz.b * bz.y)] at hEq
    have hEq : q * (bz.a * bz.x) + q * (bz.b * bz.y) = bz.x - r := by omega
    have hEq : q * (bz.a * bz.x) + q * (bz.b * bz.y) - bz.x = -r := by omega
    have hEq : (q * (bz.a * bz.x) + q * (bz.b * bz.y) - bz.x) * -1 = r := by omega
    rw [← Int.mul_assoc q bz.a bz.x] at hEq
    have hEq : ((q * bz.a) * bz.x + q * (bz.b * bz.y) - bz.x) * -1 = r := by assumption
    have hEq : ((q * bz.a) * bz.x - bz.x + q * (bz.b * bz.y)) * -1 = r := by omega
    have hEq : ((q * bz.a) * bz.x - 1 * bz.x + q * (bz.b * bz.y)) * -1 = r := by omega
    rw [Int.mul_comm (q * bz.a) bz.x, Int.mul_comm 1 bz.x] at hEq
    have hEq : (bz.x * (q * bz.a) - bz.x * 1 + q * (bz.b * bz.y)) * -1 = r := by assumption
    rw [← Int.mul_sub bz.x (q * bz.a) 1] at hEq
    have hEq : (bz.x * (q * bz.a - 1) + q * (bz.b * bz.y)) * -1 = r := by assumption
    rw [Int.add_mul (bz.x * (q * bz.a - 1)) (q * (bz.b * bz.y)) (-1)] at hEq
    have hEq : (bz.x * (q * bz.a - 1) * -1 + q * (bz.b * bz.y) * -1) = r := by assumption
    rw [Int.mul_assoc bz.x (q * bz.a - 1) (-1), Int.mul_comm bz.x ((q * bz.a - 1) * (-1))] at hEq
    rw [← Int.mul_assoc q bz.b bz.y] at hEq
    have hEq : (↑q * bz.a - 1) * -1 * ↑bz.x + ↑q * bz.b * ↑bz.y * -1 = ↑r := by assumption
    have hEq : (↑q * bz.a - 1) * -1 * ↑bz.x + ((↑q * bz.b) * ↑bz.y) * -1 = ↑r := by assumption
    rw [Int.mul_comm ((q * bz.b) * bz.y) (-1)] at hEq
    have hEq : (↑q * bz.a - 1) * -1 * ↑bz.x + -1 * ((↑q * bz.b) * ↑bz.y) = ↑r := by assumption
    rw [← Int.mul_assoc (-1) (q * bz.b) bz.y] at hEq
    have hEq : ((↑q * bz.a - 1) * -1) * ↑bz.x + (-1 * (↑q * bz.b)) * ↑bz.y = ↑r := by assumption
    let a' := (q * bz.a - 1) * -1
    let b' := (-1 * (↑q * bz.b))
    have hEq : a' * bz.x + b' * bz.y = r := by assumption

    have : r = 0 := by
      by_cases r = 0
      · trivial
      · have : (r : Int) > 0 := by omega
        have : r < d := by assumption
        have hInt : r ≥ d := by
          apply Int.ofNat_le.mp
          unfold d
          rw [rhs_equals_expr bz]
          rw [← hEq]
          apply bz.minimal a' b'
          rw [hEq]
          assumption
        have : ¬ (r < d) := by omega
        contradiction

    have hQD : q * d = bz.x := by omega
    -- The k we have is q, and we need to prove q <= bz.x and q * d = bz.x
    have : d > 0 := rhs_positive bz
    have : q ≤ bz.x := hQD ▸ Nat.le_mul_of_pos_right q this
    rw [Nat.mul_comm q d] at hQD
    exact ⟨q, this, hQD⟩

end Bezout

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

-- This recursive definition compiles because x is always reducing.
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

theorem exists_smallest_divisor (n : Nat) (h : n > 1) : ∃ x : Nat, SmallestDivisor x n :=
  have h1 : Divides n n := ⟨1, by omega⟩
  exists_smallest_divisor_recursive n n h h h1

-- This has gotta be built in somewhere, but reimplementing it was a nice exercise.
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

-- My first implementation attempt at smallest_divisor_is_prime
-- This version used classical reasoning, but you don't have to.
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
    cases zBound -- expand bounds of z into context to use more easily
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

-- Decompose composite into p * r, where p is prime.
-- This is a baby version of number_has_prime_decomp.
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

-- Prove a statement for a single list element.
theorem singleton_proof {t : Type} {p : t → Prop} (x : t) (h : p x) : (∀ y ∈ [x], p y) := by
  intro member membership
  have : member = x := List.mem_singleton.mp membership
  exact this ▸ h

-- Prove a statement for the concatenation of lists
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

-- This simple arithmetic fact was surprisingly annoying:
-- If a prime divides a composite, then there's some non-trivial factor
-- (i.e. greater than 1) leftover.
theorem composite_div_prime_has_nontrivial_factor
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

theorem number_has_prime_decomp
    (n : Nat)
    (bound : n > 0)
    : ∃ ps : List Nat, (ps.prod = n) ∧ (∀ p ∈ ps, Prime p) := by
  by_cases bound : n > 1
  · by_cases Prime n
    exact ⟨[n], List.prod_singleton, singleton_proof n ‹Prime n›⟩
    have h : Composite n := ⟨bound, ‹¬ Prime n›⟩
    let ⟨(p, r), hEq, hPrime, hLt⟩ := composite_has_prime_coeff n h
    have rBound : r > 1 := composite_div_prime_has_nontrivial_factor h hPrime hEq

    let pList : List Nat := [p]
    have pProd : pList.prod = p := List.prod_singleton
    have pAllPrimes : ∀ p ∈ pList, Prime p := singleton_proof p hPrime

    let ⟨rList, rProd, rAllPrimes⟩ := number_has_prime_decomp r (by omega)

    let out : List Nat := pList ++ rList
    have outPrime := concat_proof pList pAllPrimes rList rAllPrimes
    have : out.prod = pList.prod * rList.prod := List.prod_append
    have : out.prod = p * r := rProd ▸ (pProd ▸ this)
    have : out.prod = n := hEq ▸ this
    exact ⟨out, this, outPrime⟩
  · have eq1 : n = 1 := by omega
    exact ⟨[], by simp [eq1], by simp⟩
