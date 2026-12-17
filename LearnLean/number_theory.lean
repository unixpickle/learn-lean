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

namespace Bezout
  private theorem exists_bezout_recursive
      (x : Nat)
      (y : Nat)
      (nonzero : x > 0 ∧ y > 0)
      (a : Int)
      (b : Int)
      (positive : a*x + b*y > 0)
      : ∃ (b : Bezout), b.x = x ∧ b.y = y := by
    by_cases h : ∃ (a' : Int) (b' : Int), (a'*x + b'*y > 0) ∧ (a'*x + b'*y < a*x + b*y)
    · let ⟨a', b', positive', lt⟩ := h
      have dec : (a'*x + b'*y) < (a*x + b*y) := by omega
      have dec : (a'*x + b'*y).toNat < (a*x + b*y).toNat := by
        have posl : a'*x + b'*y > 0 := by assumption
        have posr : a*x + b*y > 0 := by assumption
        apply Int.ofNat_lt.mp
        rw [Int.toNat_of_nonneg (show 0 ≤ a'*x + b'*y by omega)]
        rw [Int.toNat_of_nonneg (show 0 ≤ a*x + b*y by omega)]
        assumption

      exact exists_bezout_recursive x y nonzero a' b' positive'
    · have minimal : ∀ (a' : Int) (b' : Int), a'*x + b'*y > 0 → a'*x + b'*y ≥ a*x + b*y := by
        intros a' b' positive'
        false_or_by_contra
        have lt : a'*x + b'*y < a*x + b*y := by omega
        exact (h ⟨a', b', positive', lt⟩)
      let bz := Bezout.mk x y a b nonzero positive minimal
      exact ⟨bz, by rfl, by rfl⟩
  termination_by (a*x + b*y).toNat

  theorem exists_bezout
      (x : Nat)
      (y : Nat)
      (nonzero : x > 0 ∧ y > 0)
      : ∃ (b : Bezout), b.x = x ∧ b.y = y :=
    exists_bezout_recursive x y nonzero 1 0 (show ((1 : Int) * x + (0 : Int) * y > 0) by omega)

  def reverse_bezout (bz : Bezout) : Bezout :=
    Bezout.mk bz.y bz.x bz.b bz.a ⟨bz.nonzero.right, bz.nonzero.left⟩ (by
      rw [← Int.add_comm (bz.a * bz.x) (bz.b * bz.y)]
      apply bz.positive
    ) (by
      intros b' a' gt
      rw [Int.add_comm (b' * ↑bz.y) (a' * ↑bz.x)] at gt
      have := (bz.minimal a' b') gt
      rw [Int.add_comm (bz.b * ↑bz.y) (bz.a * ↑bz.x), Int.add_comm (b' * ↑bz.y) (a' * ↑bz.x)]
      trivial
    )

  def rhs_int (bz : Bezout) : Int := bz.a * bz.x + bz.b*bz.y

  def rhs (bz : Bezout) : Nat := Int.toNat (rhs_int bz)

  theorem rhs_equals_rhs_int (bz : Bezout) : ↑(rhs bz) = (rhs_int bz) := by
    have : (rhs_int bz > 0) := bz.positive
    unfold rhs
    omega

  theorem rhs_positive (bz : Bezout) : (rhs bz) > 0 := by
    unfold rhs rhs_int
    have := bz.positive
    omega

  theorem reverse_bezout_eq_fields (bz : Bezout)
      : (reverse_bezout bz).x = bz.y ∧
        (reverse_bezout bz).y = bz.x ∧
        (reverse_bezout bz).a = bz.b ∧
        (reverse_bezout bz).b = bz.a := by
    have zb := reverse_bezout bz
    unfold reverse_bezout at zb
    unfold reverse_bezout
    trivial

  theorem reverse_bezout_eq (bz : Bezout)
      : (reverse_bezout bz).x = bz.y ∧
        (reverse_bezout bz).y = bz.x ∧
        (reverse_bezout bz).a = bz.b ∧
        (reverse_bezout bz).b = bz.a ∧
        (rhs bz) = (rhs (reverse_bezout bz)) := by
    have zb := reverse_bezout bz
    have ⟨x', y', a', b'⟩ := reverse_bezout_eq_fields bz
    unfold rhs rhs_int
    rw [x', y', a', b']
    rw [Int.add_comm (bz.b * ↑bz.y) (bz.a * ↑bz.x)]
    trivial

  theorem rhs_le_x (bz : Bezout) : (rhs bz) ≤ bz.x := by
    apply Int.ofNat_le.mp
    rw [rhs_equals_rhs_int bz]
    let d := bz.a * bz.x + bz.b * bz.y
    have : rhs_int bz = d := by trivial
    rw [this]
    false_or_by_contra
    have : d > bz.x := by omega
    have : bz.x > 0 := bz.nonzero.left
    have : 1*bz.x + 0*bz.y > 0 := by omega
    have : bz.a * bz.x + bz.b * bz.y ≤ 1 * bz.x + 0 * bz.y := (bz.minimal 1 0 (by omega))
    have : bz.a * bz.x + bz.b * bz.y ≤ 1 * bz.x := by omega
    have : d ≤ bz.x := by omega
    contradiction

  theorem rhs_le_y (bz : Bezout) : (rhs bz) ≤ bz.y := by
    have ⟨hx, _, _, _, hrhs⟩ := reverse_bezout_eq bz
    rw [hrhs, ← hx]
    exact rhs_le_x (reverse_bezout bz)

  theorem rhs_divides_x (bz : Bezout) : Divides (rhs bz) bz.x := by
    let d := rhs bz
    let ⟨q, r, hLt, hEq⟩ := residual_division bz.x d (rhs_positive bz)
    have hEq : ((q : Int) * (d : Int)) + (r : Int) = (bz.x : Int) := by omega

    rw [rhs_equals_rhs_int bz] at hEq
    unfold rhs_int at hEq

    let a' := (q * bz.a - 1) * -1
    let b' := (-1 * (↑q * bz.b))
    have rFormula : r = a' * bz.x + b' * bz.y := by
      apply Eq.symm
      unfold a' b'
      rw [Int.mul_assoc (-1) (q * bz.b) bz.y]
      rw [← Int.mul_comm ((q * bz.b) * bz.y) (-1)]
      rw [Int.mul_assoc q bz.b bz.y]
      rw [← Int.mul_comm bz.x ((q * bz.a - 1) * (-1)), ← Int.mul_assoc bz.x (q * bz.a - 1) (-1)]
      rw [← Int.add_mul (bz.x * (q * bz.a - 1)) (q * (bz.b * bz.y)) (-1)]
      rw [Int.mul_sub bz.x (q * bz.a) 1]
      rw [← Int.mul_comm 1 bz.x, ← Int.mul_comm (q * bz.a) bz.x]
      rw [(show (1 * (bz.x : Int)) = ↑bz.x by omega)]
      rw [Int.mul_add q (bz.a*bz.x) (bz.b * bz.y)] at hEq

      -- TODO: finish unfolding and reversing the rest of this with rw
      have hEq : q * (bz.a * bz.x) + q * (bz.b * bz.y) = bz.x - r := by omega
      have hEq : q * (bz.a * bz.x) + q * (bz.b * bz.y) - bz.x = -r := by omega
      have hEq : (q * (bz.a * bz.x) + q * (bz.b * bz.y) - bz.x) * -1 = r := by omega
      rw [← Int.mul_assoc q bz.a bz.x] at hEq
      have hEq : ((q * bz.a) * bz.x + q * (bz.b * bz.y) - bz.x) * -1 = r := by assumption
      have hEq : ((q * bz.a) * bz.x - bz.x + q * (bz.b * bz.y)) * -1 = r := by omega

      assumption

    have : r = 0 := by
      false_or_by_contra
      have : (r : Int) > 0 := by omega
      have : r < d := by assumption
      have hInt : r ≥ d := by
        apply Int.ofNat_le.mp
        unfold d
        rw [rhs_equals_rhs_int bz]
        rw [rFormula]
        apply bz.minimal a' b'
        rw [← rFormula]
        assumption
      have : ¬ (r < d) := by omega
      contradiction

    have hQD : q * d = bz.x := by omega
    -- The k we have is q, and we need to prove q <= bz.x and q * d = bz.x
    have : d > 0 := rhs_positive bz
    have : q ≤ bz.x := hQD ▸ Nat.le_mul_of_pos_right q this
    rw [Nat.mul_comm q d] at hQD
    exact ⟨q, this, hQD⟩

  theorem rhs_divides_y (bz : Bezout) : Divides (rhs bz) bz.y := by
    have ⟨hx, _, _, _, hrhs⟩ := reverse_bezout_eq bz
    rw [hrhs, ← hx]
    exact rhs_divides_x (reverse_bezout bz)

  theorem prime_rhs (bz : Bezout) (h : Prime bz.x) : ((rhs bz) = 1) ∨ ((rhs bz) = bz.x) := by
    by_cases (rhs bz) = 1
    · apply Or.inl
      assumption
    · apply Or.inr
      false_or_by_contra
      have divides := rhs_divides_x bz
      have : (rhs bz) ≤ bz.x := rhs_le_x bz
      have : (rhs bz) < bz.x := by omega
      have : (rhs bz) > 0 := rhs_positive bz
      have : (rhs bz) > 1 := by omega
      exact h.right (rhs bz) ⟨by omega, by omega⟩ divides

  theorem nondivisible_prime_rhs (bz : Bezout) (h1 : Prime bz.x) (h2 : ¬ Divides bz.x bz.y) : (rhs bz) = 1 := by
    cases prime_rhs bz h1
    · trivial
    · have : Divides (rhs bz) bz.y := rhs_divides_y (bz)
      rw [‹(rhs bz) = bz.x›] at this
      contradiction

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

theorem divides_of_prod {a b c : Nat} (h1 : Divides a b) : (Divides a (c * b)) := by
  let ⟨k, bound, hk⟩ := h1
  have : k * c ≤ c * b := by
    rw [Nat.mul_comm k c]
    apply Nat.mul_le_mul_left
    assumption
  exact ⟨k * c, by assumption, by
    rw [← Nat.mul_assoc a k c]
    rw [hk]
    rw [Nat.mul_comm b c]
  ⟩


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

theorem divides_primes_eq (a b : Nat) (h1 : Prime a) (h2 : Prime b) (h3 : Divides a b) : a = b := by
  have : a > 1 := h1.left
  have : b > 1 := h2.left
  let ⟨k, hk⟩ := h3
  false_or_by_contra
  have : (1 < a ∧ a < b) := by
    by_cases k = 0
    · have : ¬ (b > 1) := by grind
      contradiction
    · have : (k > 0) := by omega
      constructor
      omega
      have : a * k = b := hk.right
      have : (a > 0) := by omega
      have : a ≤ b := by
        rw [← hk.right]
        exact Nat.le_mul_of_pos_right a ‹0 < k›
      omega
  exact h2.right a ‹1 < a ∧ a < b› ‹Divides a b›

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
private theorem not_all_then_exists {α: Type} {p q : α → Prop} (h : ¬ (∀ x : α, p x → ¬ q x)) : ∃ x : α, p x ∧ q x := by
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

theorem composite_has_prime_divisor (n : Nat) (h : Composite n) : ∃ p : Nat, (SmallestDivisor p n) ∧ (Prime p) ∧ Divides p n := by
  let ⟨p, hp⟩ := exists_smallest_divisor n h.left
  have : Prime p := smallest_divisor_is_prime p n hp
  exact ⟨p, by assumption, by assumption, hp.right.left⟩

-- Decompose composite into p * r, where p is prime.
-- This is a baby version of number_has_prime_decomp.
theorem composite_has_prime_coeff
    (n : Nat)
    (h : Composite n)
    : ∃ (p : Nat) (r : Nat), (p * r = n) ∧ SmallestDivisor p n ∧ Prime p ∧ r < n := by
  let ⟨p, pSmallest, pPrime, k, hk⟩ := composite_has_prime_divisor n h
  exact ⟨p, k, by
    constructor
    exact hk.right
    constructor
    exact pSmallest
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
  ⟩

-- Prove a statement for a single list element.
theorem singleton_proof {t : Type} {p : t → Prop} (x : t) (h : p x) : (∀ y ∈ [x], p y) := by
  intro member membership
  have : member = x := List.mem_singleton.mp membership
  exact this ▸ h

-- Prove a statement for the concatenation of lists
theorem cons_proof
    {t : Type}
    {p : t → Prop}
    (a : t)
    (h1 : p a)
    (as : List t)
    (h2 : ∀ y ∈ as, p y)
    : (∀ y ∈ a :: as, p y) := by
  intro member membership
  cases (List.mem_cons.mp membership)
  · exact ‹member = a› ▸ h1
  · exact h2 member ‹member ∈ as›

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

def ListSorted : List Nat → Prop
  | [] => True
  | _ :: List.nil => True
  | a :: (b :: bs) => a ≤ b ∧ ListSorted (b :: bs)

theorem sorted_empty : ListSorted [] := by
  unfold ListSorted
  trivial

theorem sorted_singleton {a : Nat} : ListSorted [a] := by
  unfold ListSorted
  trivial

theorem all_lt
    {a : Nat}
    {as : List Nat}
    (ps : List Nat)
    (h1 : ListSorted ps)
    (h2 : ps = (a :: as))
    : ∀ x ∈ ps, x ≥ a := by
  intro x
  intro membership
  unfold ListSorted at h1
  rw [h2] at h1
  split at h1
  · contradiction
  · next a' heq =>
    have aa' : a = a' := by injection ‹(a :: as) = [a']›
    have : ps = [a'] := by
      rw [← heq]
      exact h2
    have : x = a' := List.mem_singleton.mp (this ▸ membership)
    rw [this, aa']
    omega
  · next a' b bs heq =>
    let ⟨bounded, sorted⟩ := h1
    have aa' : a = a' := by injection heq
    cases List.mem_cons.mp (h2 ▸ membership)
    · omega
    · have aToB : as = b :: bs := by injection (aa' ▸ heq)
      have membership : x ∈ (b :: bs) := by
        rw [← aToB]
        assumption
      rw [← aa'] at bounded
      have : x ≥ b := all_lt (b :: bs) sorted (by rfl) x membership
      omega

theorem sorted_concat_means_sorted_tail (a : Nat) (as : List Nat) (h : ListSorted (a :: as)) : ListSorted as := by
  unfold ListSorted at h
  split at h
  · contradiction
  · next head heq =>
    have : as = [] := by injection ‹a :: as = [head]›
    rw [this]
    exact sorted_empty
  · next a b bs heq =>
    have : as = (b :: bs) := by injection heq
    exact this ▸ h.right

theorem prod_is_pos (l : List Nat) (hpos : ∀ n ∈ l, n > 0) : l.prod > 0 := by
  cases h : l
  · simp
  · next x xs =>
    have hdist : (x :: xs).prod = x * xs.prod := List.prod_cons
    rw [hdist]
    have : 0 < xs.prod := prod_is_pos xs fun (n) => by
      intro hin
      have h1 : n ∈ (x :: xs) := List.mem_cons_of_mem x hin
      rw [← h] at h1
      exact hpos n h1
    have : 0 < x := by
      apply hpos
      rw [h]
      apply List.mem_cons_self
    apply Nat.mul_pos
    repeat assumption

theorem el_divides_prod (n : Nat) (l : List Nat) (h1 : n ∈ l) (h2 : ∀ n ∈ l, n > 0) : Divides n l.prod := by
  have prodPos : l.prod > 0 := prod_is_pos l h2
  cases hPd : l
  · -- Empty list cannot contain any elements, so we get a contradiction
    simp [hPd] at h1
  · next head tail =>
    cases List.mem_cons.mp (hPd ▸ h1)
    · have : (head :: tail).prod = head * tail.prod := by simp
      rw [this, ‹n = head›]
      have : (head :: tail).prod > 0 := hPd ▸ prodPos
      have OneLtHead : head > 0 := (h2 head (show head ∈ l by
        rw [hPd]
        exact List.mem_cons_self
      ))
      have OneLeHead : 1 ≤ head := by omega
      have : 0 < head := by omega
      have lt : tail.prod ≤ head * tail.prod := by
        rw [Nat.mul_comm head tail.prod]
        rw (config := { occs := .pos [1] }) [(show tail.prod = tail.prod * 1 by simp)]
        exact Nat.mul_le_mul_left tail.prod OneLeHead
      constructor
      constructor
      exact lt
      rfl
    · have : Divides n tail.prod := by
        exact el_divides_prod n tail (show n ∈ tail by assumption) fun (x) => by
          intro hInTail
          have : x ∈ head :: tail := List.mem_cons_of_mem head ‹x ∈ tail›
          rw [← hPd] at this
          apply h2 x this
      have : (head :: tail).prod = head * tail.prod := by simp
      rw [this]
      apply divides_of_prod ‹Divides n tail.prod›

theorem prime_product_unsplittable_b (a : Nat) (b : Nat) (p : Nat) (positive : a > 0 ∧ b > 0) (hp : Prime p) (h1 : Divides p (a*b)) (h2 : ¬ Divides p a) : Divides p b := by
  have := hp.left
  let ⟨bz, eqx, eqy⟩ := Bezout.exists_bezout p a ⟨show p > 0 by omega, positive.left⟩
  have hp' : Prime bz.x := eqx ▸ hp
  have h2' : ¬ Divides bz.x bz.y := eqx ▸ eqy ▸ h2

  -- Our linear combination should be 1 since p doesn't divide a
  have : bz.a * p + bz.b * a = 1 := by
    rw [← eqx, ← eqy]
    rw [show (bz.a * ↑bz.x + bz.b * ↑bz.y = bz.rhs_int) by rfl]
    rw [← bz.rhs_equals_rhs_int]
    apply Int.ofNat_inj.mpr
    exact bz.nondivisible_prime_rhs hp' h2'

  -- Multiply both sides by b
  have : ((bz.a * p + bz.b * a) * b = 1 * b) := congrArg (· * (b : Int)) this
  have expr : ((bz.a * p + bz.b * a) * b = b) := by omega

  -- Since p divides a * b, we can substitute a * b = p * k
  let ⟨k, hk⟩ := h1
  have : p * k = a * b := hk.right
  have hpk : p * k = (a : Int) * (b : Int) := by omega

  -- Separate out the factor of p in expr
  have : (bz.a * b + bz.b * k) * p = ↑b := by
    rw [Int.add_mul]
    rw [Int.mul_assoc, Int.mul_comm b p, ← Int.mul_assoc]
    rw [Int.mul_assoc bz.b k p, Int.mul_comm k p]
    rw [hpk]
    rw [← Int.mul_assoc bz.b (a : Int) (b : Int)]
    rw [← Int.add_mul (bz.a * p) (bz.b * a) b]
    exact expr
  let c := (bz.a * b + bz.b * k)
  have cpEqB : c * p = b := by assumption

  -- We need to prove that c is positive and then turn the whole
  -- expression into a nat.
  have : (b : Int) > 0 := by omega
  by_cases hc : c ≤ 0
  · have : (p : Int) > 0 := by omega
    have : (b : Int) ≤ 0 := by
      rw [← cpEqB]
      apply Int.mul_nonpos_of_nonpos_of_nonneg
      repeat omega
    have : ¬ (b : Int) > 0 := by omega
    contradiction
  · let k1 := Int.toNat c
    have hLt : k1 ≤ b := by
      apply Int.ofNat_le.mp
      rw [show k1 = c by omega]
      rw [show c = c * 1 by omega]
      rw [← ‹c * p = b›]
      exact Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ p by omega) (show 0 ≤ c by omega)
    have hMult : p * k1 = b := by
      apply Int.ofNat_inj.mp
      rw [← Int.ofNat_mul_ofNat]
      rw [show k1 = c by omega]
      rw [Int.mul_comm]
      exact cpEqB
    exact ⟨k1, hLt, hMult⟩

theorem prime_product_unsplittable (a : Nat) (b : Nat) (p : Nat) (positive : a > 0 ∧ b > 0) (hp : Prime p) (hd : Divides p (a * b)) : (Divides p a) ∨ (Divides p b) := by
  by_cases Divides p a
  · exact Or.inl ‹Divides p a›
  · exact Or.inr (prime_product_unsplittable_b a b p positive hp hd ‹¬ Divides p a›)

structure PrimeDecomp : Type where
  n : Nat
  ps : List Nat
  positive : n > 0
  prod : ps.prod = n
  primes : ∀ p ∈ ps, Prime p
  sorted : ListSorted ps

namespace PrimeDecomp

  theorem el_divides_n (pd : PrimeDecomp) (n : Nat) (h : n ∈ pd.ps) : Divides n pd.n := by
    rw [← pd.prod]
    apply el_divides_prod
    exact h
    intro n hin
    have : n > 1 := (pd.primes n hin).left
    omega

  theorem number_has_prime_decomp
      (n : Nat)
      (bound : n > 0)
      : ∃ p : PrimeDecomp, p.n = n := by
    by_cases bound : n > 1
    · by_cases Prime n
      · let x := PrimeDecomp.mk n [n] (by omega) List.prod_singleton (singleton_proof n ‹Prime n›) sorted_singleton
        exact ⟨x, rfl⟩
      · have h : Composite n := ⟨bound, ‹¬ Prime n›⟩
        let ⟨p, r, hEq, hSmallest, hPrime, hLt⟩ := composite_has_prime_coeff n h
        have rBound : r > 1 := composite_div_prime_has_nontrivial_factor h hPrime hEq
        have : p ≤ n := by
          rw [← hEq]
          have : p > 1 := hPrime.left
          conv => lhs ; rw [show (p = p * 1) by omega]
          apply Nat.le_iff_lt_or_eq.mpr
          apply Or.inl
          exact Nat.mul_lt_mul_of_pos_left (show 1 < r by omega) (show p > 0 by omega)
        have : Divides r n := ⟨p, by omega, (Nat.mul_comm r p) ▸ hEq⟩

        let pList : List Nat := [p]
        have pProd : pList.prod = p := List.prod_singleton

        let ⟨rp, rpn⟩ := number_has_prime_decomp r (by omega)

        let out : List Nat := p :: rp.ps
        have outPrime := cons_proof p hPrime rp.ps rp.primes
        have : out.prod = pList.prod * rp.ps.prod := pProd ▸ List.prod_cons
        have : out.prod = p * r := rpn ▸ rp.prod ▸ pProd ▸ this
        have hProd : out.prod = n := hEq ▸ this

        have hSorted : ListSorted out := by
          unfold ListSorted
          unfold out
          split
          · trivial
          · trivial
          · next a' b' bs' heq =>
            have : p = a' := by injection heq
            have rpIsConcat : rp.ps = b' :: bs' := by injection heq
            have : b' ∈ rp.ps := rpIsConcat ▸ List.mem_cons_self
            have : Divides b' r := rpn ▸ el_divides_n rp b' this
            have : Divides b' n := divides_trans ‹Divides b' r› ‹Divides r n›
            have : Prime b' := rp.primes b' ‹b' ∈ rp.ps›
            have : b' ≥ p := by
              false_or_by_contra
              have : b' < p := by omega
              have : b' ≥ p := by
                apply hSmallest.right.right
                constructor
                exact ‹Prime b'›.left
                assumption
              contradiction
            constructor
            omega
            exact rpIsConcat ▸ rp.sorted

        let x := PrimeDecomp.mk n out (by omega) hProd outPrime hSorted

        exact ⟨x, rfl⟩
    · have eq1 : n = 1 := by omega
      let x := PrimeDecomp.mk 1 [] (by simp) (by simp) (by simp) (by trivial)
      exact ⟨x, eq1 ▸ rfl⟩

  theorem divides_n_is_el (pd : PrimeDecomp) (p : Nat) (h1 : Prime p) (h2 : Divides p pd.n) : p ∈ pd.ps := by
    cases hPd : pd.ps
    · have : pd.n = 1 := by
        rw [← pd.prod, hPd]
        simp
      let ⟨x, _, hx⟩ := h2
      have eq1 : p * x = 1 := by
        rw [← ‹pd.n = 1›]
        assumption
      have : p > 1 := h1.left
      by_cases hZero : x = 0
      · have : p * x = 0 := by
          rw [hZero]
          omega
        have : ¬ (p * x = 0) := by omega
        contradiction
      · grind
    · next head tail =>
        have : head ∈ pd.ps := by
          rw [hPd]
          simp
        have : head > 1 := (pd.primes head this).left
        have : head > 0 := by omega

        have : tail.prod > 0 := prod_is_pos tail (by
          intro n nInTail
          have : n ∈ (head :: tail) := List.mem_cons_of_mem head nInTail
          have : n ∈ pd.ps := by
            rw [hPd]
            assumption
          have : n > 1 := (pd.primes n this).left
          omega
        )
        have : pd.n = head * tail.prod := by
          rw [← pd.prod, hPd]
          simp
        have : Divides p (head * tail.prod) := by
          rw [← this]
          assumption
        cases prime_product_unsplittable head tail.prod p ⟨by assumption, by assumption⟩ h1 this
        · have : p = head := by
            have : p > 1 := h1.left
            have : Prime head := pd.primes head (by
              rw [hPd]
              simp
            )
            apply divides_primes_eq
            repeat assumption
          simp
          apply Or.inl
          assumption
        · let in_tail : (x : Nat) → (x ∈ tail) → (x ∈ pd.ps) := by
            intro x hx
            have : x ∈ (head :: tail) := List.mem_cons_of_mem head hx
            rw [hPd]
            assumption
          have nPos : tail.prod > 0 := prod_is_pos tail (by
            intro x hx
            have : x > 1 := (pd.primes x (in_tail x hx)).left
            omega
          )
          let newPD := PrimeDecomp.mk tail.prod tail nPos rfl (by
            intro x hx
            exact pd.primes x (in_tail x hx)
          ) (sorted_concat_means_sorted_tail head tail (hPd ▸ pd.sorted))
          have : newPD.n < pd.n := by
            rw [← newPD.prod, (show newPD.ps = tail by rfl)]
            rw [← pd.prod, hPd]
            simp
            have : tail.prod > 0 := by
              rw [newPD.prod]
              exact newPD.positive
            exact (Nat.lt_mul_iff_one_lt_left ‹tail.prod > 0›).mpr ‹head > 1›
          have : p ∈ tail := divides_n_is_el newPD p h1 ‹Divides p tail.prod›
          simp
          apply Or.inr
          assumption
termination_by pd.n

end PrimeDecomp
