def Divides (a : Nat) (b : Nat) : Prop :=
  -- The x ≤ b was a relic of me trying to make Divides decidable,
  -- and it makes future proofs harder, but I guess I'll keep it just
  -- to force myself to work harder and learn more.
  ∃ x : Nat, (x ≤ b) ∧ a * x = b

def Prime (n : Nat) : Prop :=
  n > 1 ∧ (∀ x : Nat, (1 < x ∧ x < n) → ¬ Divides x n)

def Composite (n : Nat) : Prop := (n > 1) ∧ (¬ Prime n)

def SmallestDivisor (x : Nat) (n : Nat) : Prop :=
  (x > 1) ∧ (Divides x n) ∧ (∀ y : Nat, (y > 1) ∧ (Divides y n) → x ≤ y)

def CommonDivisor (n : Nat) (x : Nat) (y : Nat) : Prop := Divides n x ∧ Divides n y

def GCD (n : Nat) (x : Nat) (y : Nat) : Prop :=
  CommonDivisor n x y ∧ ∀ n' : Nat, CommonDivisor n' x y → n' ≤ n

theorem residual_division (a b : Nat) (h : b > 0) : ∃ (d : Nat) (r : Nat), (r < b) ∧ (d*b + r = a) := by
  let rec loop (a : Nat) (b : Nat) (d : Nat) (r : Nat) (h1 : b > 0) (h2 : d*b + r = a)
      : ∃ (d' : Nat) (r' : Nat), (r' < b) ∧ (d' * b + r' = a) := by
    by_cases r < b
    · exact ⟨d, r, ‹r < b›, h2⟩
    · let d' := d + 1
      let r' := r - b
      have : d' * b + r' = a := by grind
      exact loop a b d' r' (by omega) this
  let r := a
  let d := 0
  exact loop a b d r h (by simp [r, d])

theorem zero_divides_only_zero {a : Nat} (h : Divides 0 a) : a = 0 := by
  let ⟨x, hx⟩ := h
  have : 0 * x = a := hx.right
  apply Eq.symm
  omega

theorem everything_divides_zero {a : Nat} : Divides a 0 := by
  constructor
  let x : Nat := 0
  have h1 : x ≤ 0 := by trivial
  have h2 : a * x = 0 := by omega
  exact ⟨h1, h2⟩

theorem self_divides_self {a : Nat} : Divides a a := by
  by_cases h : a = 0
  · rw [h]
    exact everything_divides_zero
  · exact ⟨1, by omega⟩

theorem divisor_le_dividend {a b : Nat} (h : Divides a b) (pos : 0 < b) : a ≤ b := by
  let ⟨r, _⟩ := h
  cases r <;> grind

theorem divides_of_prod {a b c : Nat} (h1 : Divides a b) : (Divides a (c * b)) := by
  let ⟨k, bound, hk⟩ := h1
  have : k * c ≤ c * b := by
    rw [Nat.mul_comm k c]
    exact Nat.mul_le_mul_left c bound
  exact ⟨k * c, by assumption, by grind [Nat.mul_assoc a k c, Nat.mul_comm b c]⟩

theorem divides_trans {a b c : Nat} (h1 : Divides a b) (h2 : Divides b c) : (Divides a c) := by
  by_cases aZero : (a = 0)
  · have bZero : b = 0 := zero_divides_only_zero (aZero ▸ h1)
    have cZero : c = 0 := zero_divides_only_zero (bZero ▸ h2)
    simp [cZero]
    apply everything_divides_zero
  · by_cases bZero : (b = 0)
    · have cZero : c = 0 := zero_divides_only_zero (bZero ▸ h2)
      simp [cZero]
      apply everything_divides_zero
    · let ⟨k1, ha⟩ := h1
      let ⟨k2, hb⟩ := h2
      have h3 : a * (k1 * k2) = c := by grind
      apply Exists.intro (k1 * k2)
      cases a <;> grind

theorem divides_primes_eq {a b : Nat} (h1 : Prime a) (h2 : Prime b) (h3 : Divides a b) : a = b := by
  have : a > 1 := h1.left
  have : b > 1 := h2.left
  let ⟨k, hk⟩ := h3
  false_or_by_contra
  cases k <;> grind [h2.right]

-- A minimal integer linear combination of two natural numbers.
-- The rhs happens to be the GCD of the two numbers.
structure Bezout : Type where
  x : Nat
  y : Nat
  a : Int
  b : Int
  nonzero : x > 0 ∧ y > 0
  positive : a*x + b*y > 0
  minimal : ∀ (a' : Int) (b' : Int), a'*x + b'*y > 0 → a*x + b*y ≤ a'*x + b'*y

namespace Bezout

  theorem exists_bezout
      {x : Nat}
      {y : Nat}
      (xPos : 0 < x)
      (yPos : 0 < y)
      : ∃ (b : Bezout), b.x = x ∧ b.y = y :=
    let rec loop
        {x : Nat}
        {y : Nat}
        (nonzero : x > 0 ∧ y > 0)
        {a : Int}
        {b : Int}
        (positive : a*x + b*y > 0)
        : ∃ (b : Bezout), b.x = x ∧ b.y = y := by
      by_cases h : ∃ (a' : Int) (b' : Int), (a'*x + b'*y > 0) ∧ (a'*x + b'*y < a*x + b*y)
      · let ⟨a', b', positive', lt⟩ := h
        exact loop nonzero positive'
      · have minimal : ∀ (a' : Int) (b' : Int), a'*x + b'*y > 0 → a'*x + b'*y ≥ a*x + b*y := by
          intros a' b' positive'
          false_or_by_contra
          have lt : a'*x + b'*y < a*x + b*y := by omega
          exact (h ⟨a', b', positive', lt⟩)
        let bz := Bezout.mk x y a b nonzero positive minimal
        exact ⟨bz, by rfl, by rfl⟩
    termination_by (a*x + b*y).toNat
    loop ⟨xPos, yPos⟩ (show ((1 : Int) * x + (0 : Int) * y > 0) by omega)

  def rhs_int (bz : Bezout) : Int := bz.a * bz.x + bz.b*bz.y

  def rhs (bz : Bezout) : Nat := Int.toNat (bz.rhs_int)

  theorem rhs_equals_rhs_int (bz : Bezout) : ↑bz.rhs = (bz.rhs_int) := by
    grind [rhs, rhs_int, bz.positive]

  theorem rhs_positive (bz : Bezout) : bz.rhs > 0 := by
    grind [rhs, rhs_int, bz.positive]

  -- Reverse the x and y (and corresponding coefficients)
  def reverse (bz : Bezout) : Bezout :=
    Bezout.mk bz.y bz.x bz.b bz.a ⟨bz.nonzero.right, bz.nonzero.left⟩ (by
      grind [Int.add_comm, bz.positive]
    ) (by
      intros b' a' gt
      rw [Int.add_comm (b' * ↑bz.y) (a' * ↑bz.x)] at gt
      simp [Int.add_comm, (bz.minimal a' b') gt]
    )

  theorem reverse_eq_fields (bz : Bezout)
      : bz.reverse.x = bz.y ∧
        bz.reverse.y = bz.x ∧
        bz.reverse.a = bz.b ∧
        bz.reverse.b = bz.a := by
    trivial

  theorem reverse_eq (bz : Bezout)
      : bz.reverse.x = bz.y ∧
        bz.reverse.y = bz.x ∧
        bz.reverse.a = bz.b ∧
        bz.reverse.b = bz.a ∧
        bz.rhs = bz.reverse.rhs := by
    have ⟨x', y', a', b'⟩ := bz.reverse_eq_fields
    unfold rhs rhs_int
    rw [x', y', a', b']
    simp [Int.add_comm]

  theorem rhs_le_x (bz : Bezout) : bz.rhs ≤ bz.x := by
    apply Int.ofNat_le.mp
    rw [bz.rhs_equals_rhs_int]
    let d := bz.a * bz.x + bz.b * bz.y
    have : bz.rhs_int = d := by trivial
    rw [this]
    false_or_by_contra
    have : bz.x > 0 := bz.nonzero.left
    have : bz.a * bz.x + bz.b * bz.y ≤ 1 * bz.x + 0 * bz.y := (bz.minimal 1 0 (by omega))
    have : d ≤ bz.x := by omega
    contradiction

  theorem rhs_le_y (bz : Bezout) : bz.rhs ≤ bz.y := by
    have ⟨hx, _, _, _, hrhs⟩ := reverse_eq bz
    rw [hrhs, ← hx]
    exact rhs_le_x bz.reverse

  theorem rhs_divides_x (bz : Bezout) : Divides bz.rhs bz.x := by
    let d := bz.rhs
    let ⟨q, r, hLt, hEq⟩ := residual_division bz.x d bz.rhs_positive
    have hEq : ((q : Int) * (d : Int)) + (r : Int) = (bz.x : Int) := by omega

    rw [bz.rhs_equals_rhs_int] at hEq
    unfold rhs_int at hEq

    let a' := (q * bz.a - 1) * -1
    let b' := (-1 * (↑q * bz.b))
    have rFormula : r = a' * bz.x + b' * bz.y := by grind

    have : r = 0 := by
      false_or_by_contra
      have : r ≥ d := by
        apply Int.ofNat_le.mp
        unfold d
        rw [bz.rhs_equals_rhs_int]
        rw [rFormula]
        apply bz.minimal a' b'
        grind
      grind

    have hQD : q * d = bz.x := by omega
    -- The k we have is q, and we need to prove q <= bz.x and q * d = bz.x
    have bound : q ≤ bz.x := hQD ▸ Nat.le_mul_of_pos_right q bz.rhs_positive
    rw [Nat.mul_comm q d] at hQD
    exact ⟨q, bound, hQD⟩

  theorem rhs_divides_y (bz : Bezout) : Divides bz.rhs bz.y := by
    have ⟨hx, _, _, _, hrhs⟩ := bz.reverse_eq
    rw [hrhs, ← hx]
    exact bz.reverse.rhs_divides_x

  theorem prime_rhs (bz : Bezout) (h : Prime bz.x) : (bz.rhs = 1) ∨ (bz.rhs = bz.x) := by
    by_cases bz.rhs = 1
    · apply Or.inl
      assumption
    · apply Or.inr
      false_or_by_contra
      have divides := rhs_divides_x bz
      have : bz.rhs > 1 ∧ bz.rhs < bz.x := by grind [bz.rhs_positive, bz.rhs_le_x]
      apply h.right
      repeat trivial

  theorem nondivisible_prime_rhs (bz : Bezout) (h1 : Prime bz.x) (h2 : ¬ Divides bz.x bz.y) : bz.rhs = 1 := by
    cases prime_rhs bz h1
    · trivial
    · have : Divides bz.x bz.y := by
        rw [← ‹bz.rhs = bz.x›]
        exact bz.rhs_divides_y
      contradiction

  private theorem common_divisor_rhs
      (bz : Bezout)
      {n : Nat}
      (h : CommonDivisor n bz.x bz.y)
      : Divides n bz.rhs := by
    let ⟨rx, rxBound, hrx⟩ := h.left
    let ⟨ry, ryBound, hry⟩ := h.right
    have : bz.rhs_int = bz.a * (n * rx) + bz.b * (n * ry) := by
      simp [rhs_int, ← hrx, ← hry]
    let c := bz.a * rx + bz.b * ry
    have hnc : bz.rhs_int = n * c := by grind
    have : bz.rhs_int > 0 := by grind [rhs_int, bz.positive]
    have : c > 0 := by
      false_or_by_contra
      have : bz.rhs_int ≤ 0 := by
        rw [hnc]
        exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      grind
    let cNat := Int.toNat c
    have : n * cNat = bz.rhs := by grind [bz.rhs_equals_rhs_int]
    have : cNat ≤ bz.rhs := by cases n <;> grind
    exact ⟨cNat, by trivial⟩

  theorem rhs_is_gcd (bz : Bezout) : GCD bz.rhs bz.x bz.y := by
    constructor
    exact ⟨bz.rhs_divides_x, bz.rhs_divides_y⟩
    intros n nCommon
    apply divisor_le_dividend
    exact common_divisor_rhs bz nCommon
    exact bz.rhs_positive

end Bezout

theorem exists_smallest_divisor (n : Nat) (h : n > 1) : ∃ x : Nat, SmallestDivisor x n :=
  let rec loop
      {n : Nat}
      {x : Nat}
      (h1 : n > 1)
      (h2 : x > 1)
      (h3 : Divides x n)
      : ∃ y : Nat, SmallestDivisor y n := by
    by_cases hasLower : ∃ y : Nat, (y > 1) ∧ (y < x) ∧ Divides y n
    · let ⟨_, _, _, _⟩ := hasLower -- expand into context for recursive args
      apply loop
      repeat assumption
    · apply Exists.intro x
      grind [SmallestDivisor]
  termination_by x
  loop h h self_divides_self

-- Every composite number has some divisor
theorem composite_has_divisor
    {n : Nat}
    (h : Composite n)
    : ∃ x : Nat, (x > 1 ∧ x < n) ∧ (Divides x n) := by
  unfold Composite at h
  cases h
  have : ¬ (∀ x : Nat, (1 < x ∧ x < n) → ¬ Divides x n) := (‹¬ Prime n› ⟨‹n > 1›, ·⟩)
  grind

-- My first implementation attempt at smallest_divisor_is_prime
-- This version used classical reasoning, but you don't have to.
example (x : Nat) (n : Nat) (h1 : SmallestDivisor x n) : Prime x := by
  apply Classical.byContradiction
  intros
  have xComp : Composite x := ⟨h1.left, ‹¬ Prime x›⟩
  let ⟨factor, proof⟩ := composite_has_divisor xComp
  cases proof.left -- Get factor > 1 and factor < x into the context
  cases proof -- Get Divides x n and the for all statement into context
  let ⟨_, h2⟩  := h1.right
  have : Divides factor n := divides_trans ‹Divides factor x› ‹Divides x n›
  have : factor ≥ x := (h2 factor) ⟨‹factor > 1›, ‹Divides factor n›⟩
  have : ¬ (factor < x) := by omega
  contradiction

theorem smallest_divisor_is_prime (x : Nat) (n : Nat) (h : SmallestDivisor x n) : Prime x := by
  constructor
  · exact h.left
  · intro z zBound
    cases zBound -- expand bounds of z into context to use more easily
    -- We are proving (¬Divides z x), i.e. we are a function
    -- that proves False from (Divides z x).
    intro (h1 : Divides z x)
    have : Divides z n := divides_trans h1 h.right.left
    have : ¬ (z < x) := by
      simp
      apply (show ∀ (y : Nat), y > 1 ∧ Divides y n → y ≥ x from h.right.right)
      trivial
    contradiction

theorem composite_has_prime_divisor (n : Nat) (h : Composite n) : ∃ p : Nat, (SmallestDivisor p n) ∧ (Prime p) ∧ Divides p n := by
  let ⟨p, hp⟩ := exists_smallest_divisor n h.left
  have : Prime p := smallest_divisor_is_prime p n hp
  exact ⟨p, by assumption, by assumption, hp.right.left⟩

-- Decompose composite into p * r, where p is the smallest prime factor.
-- This is a baby version of prime decomposition.
theorem composite_has_prime_coeff
    (n : Nat)
    (h : Composite n)
    : ∃ (p : Nat) (r : Nat), (p * r = n) ∧ SmallestDivisor p n ∧ Prime p ∧ r < n := by
  let ⟨p, pSmallest, pPrime, k, hk⟩ := composite_has_prime_divisor n h
  have kBound : k < n := by cases p <;> cases k <;> grind [hk.right, pPrime.left, h.left]
  exact ⟨p, k, hk.right, pSmallest, pPrime, kBound⟩

def ListSorted : List Nat → Prop
  | [] => True
  | _ :: List.nil => True
  | a :: (b :: bs) => a ≤ b ∧ ListSorted (b :: bs)

namespace ListSorted

  theorem empty : ListSorted [] := by unfold ListSorted ; trivial
  theorem singleton {a : Nat} : ListSorted [a] := by unfold ListSorted ; trivial
  theorem tail {a : Nat} {as : List Nat} (h : ListSorted (a :: as)) : ListSorted as := by
    unfold ListSorted at h
    split at h <;> grind [empty]

  theorem first_le_rest
      {a : Nat}
      {as : List Nat}
      {ps : List Nat}
      (h1 : ListSorted ps)
      (h2 : ps = (a :: as))
      : ∀ x ∈ ps, a ≤ x := by
    intro x membership
    unfold ListSorted at h1
    rw [h2] at h1
    split at h1
    · contradiction
    · next a' heq =>
      have aa' : a = a' := by injection ‹(a :: as) = [a']›
      have : ps = [a] := by rw [aa', ← heq, h2]
      grind
    · next a' b bs heq =>
      let ⟨bounded, sorted⟩ := h1
      have aa' : a = a' := by injection heq
      cases List.mem_cons.mp (h2 ▸ membership)
      · omega
      · have : as = b :: bs := by injection (aa' ▸ heq) -- needed for termination
        have membership : x ∈ (b :: bs) := by grind
        rw [← aa'] at bounded
        have : x ≥ b := sorted.first_le_rest (by rfl) x membership
        omega

end ListSorted

namespace ListUtils

  -- Prove a statement for the concatenation of lists
  private theorem cons_proof
      {t : Type}
      {p : t → Prop}
      {a : t}
      {as : List t}
      (h1 : p a)
      (h2 : ∀ y ∈ as, p y)
      : (∀ y ∈ a :: as, p y) := by
    intro member membership
    cases (List.mem_cons.mp membership)
    · exact ‹member = a› ▸ h1
    · exact h2 member ‹member ∈ as›

  private theorem prod_is_pos (l : List Nat) (hpos : ∀ n ∈ l, n > 0) : l.prod > 0 := by
    cases h : l
    · simp
    · next x xs =>
      simp
      have : 0 < xs.prod := prod_is_pos xs (by grind)
      have : 0 < x := by
        apply hpos
        grind
      apply Nat.mul_pos
      repeat assumption

  private theorem mem_divides_prod
      {n : Nat}
      {l : List Nat}
      (h1 : n ∈ l)
      (h2 : ∀ n ∈ l, n > 0)
      : Divides n l.prod := by
    have prodPos : l.prod > 0 := prod_is_pos l h2
    cases hPd : l

    -- Empty list cannot contain any elements, so we get a contradiction
    simp [hPd] at h1

    next head tail =>
    cases List.mem_cons.mp (hPd ▸ h1)
    · simp [‹n = head›]
      have lt : tail.prod ≤ head * tail.prod := by cases head <;> grind
      grind [Divides]
    · simp
      have : Divides n tail.prod := mem_divides_prod ‹n ∈ tail› (by grind)
      exact divides_of_prod ‹Divides n tail.prod›

end ListUtils

theorem prime_product_unsplittable
    {a b p : Nat}
    (positive : a > 0 ∧ b > 0)
    (hp : Prime p)
    (h1 : Divides p (a * b))
    : (Divides p a) ∨ (Divides p b) := by
  -- Split into easy cases: p | a and ¬ (p | a)
  by_cases h2 : Divides p a
  exact Or.inl ‹Divides p a›

  -- Case where p does not divide a
  apply Or.inr
  have := hp.left
  let ⟨bz, eqx, eqy⟩ := Bezout.exists_bezout (show p > 0 by omega) positive.left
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
  have expr : ((bz.a * p + bz.b * a) * b = b) := by grind

  -- Since p divides a * b, we can substitute a * b = p * k
  let ⟨k, hk⟩ := h1
  have : p * k = a * b := hk.right
  have hpk : p * k = (a : Int) * (b : Int) := by omega

  -- Separate out the factor of p in expr
  have : (bz.a * b + bz.b * k) * p = ↑b := by grind
  let c := (bz.a * b + bz.b * k)
  have cpEqB : c * p = b := by assumption

  -- We need to prove that c is positive and then turn the whole
  -- expression into a nat.
  have : (b : Int) > 0 := by omega
  have : c > 0 := by
    false_or_by_contra
    have : (p : Int) > 0 := by omega
    have : (b : Int) ≤ 0 := by
      rw [← cpEqB]
      apply Int.mul_nonpos_of_nonpos_of_nonneg
      repeat omega
    grind

  let k1 := Int.toNat c
  have hMult : p * k1 = b := by grind
  have hLt : k1 ≤ b := by cases p <;> grind
  exact ⟨k1, hLt, hMult⟩


structure PrimeDecomp : Type where
  n : Nat
  ps : List Nat
  positive : n > 0
  prod : ps.prod = n
  primes : ∀ p ∈ ps, Prime p
  sorted : ListSorted ps

namespace PrimeDecomp

  theorem divides_if_mem (pd : PrimeDecomp) {n : Nat} (h : n ∈ pd.ps) : Divides n pd.n := by
    rw [← pd.prod]
    apply ListUtils.mem_divides_prod (by grind) (fun n hn => by
      have := (pd.primes n hn).left
      omega
    )

  theorem exists_if_pos
      (n : Nat)
      (bound : n > 0)
      : ∃ p : PrimeDecomp, p.n = n := by
    by_cases bound : ¬ (n > 1)

    -- Case where n = 1
    let x := PrimeDecomp.mk 1 [] (by simp) (by simp) (by simp) (by trivial)
    exact ⟨x, (show n = 1 by omega) ▸ rfl⟩

    -- Case where n > 1
    simp at bound
    by_cases Prime n

    -- Case where n is prime
    let x := PrimeDecomp.mk n [n] (by omega) List.prod_singleton (by grind) ListSorted.singleton
    exact ⟨x, rfl⟩

    -- Case where n is composite
    have h : Composite n := ⟨bound, ‹¬ Prime n›⟩
    let ⟨p, r, hEq, hSmallest, hPrime, hLt⟩ := composite_has_prime_coeff n h
    have : r ≠ 0 := by grind
    have rBound : r > 1 := by grind

    have : p ≤ n := by cases r <;> grind
    have : Divides r n := ⟨p, by omega, by grind⟩

    let ⟨rp, rpn⟩ := exists_if_pos r (by omega)

    let out : List Nat := p :: rp.ps
    have hOutPrime := ListUtils.cons_proof hPrime rp.primes
    have hOutProd : out.prod = n := by grind [rp.prod]
    have hOutSorted : ListSorted out := by
      unfold ListSorted
      unfold out
      split
      · trivial
      · trivial
      · next _ b' _ _ =>
        have : Divides b' r := by grind [divides_if_mem]
        have : Divides b' n := by grind [divides_trans]
        have : Prime b' := by grind
        have : b' ≥ p := hSmallest.right.right b' ⟨‹Prime b'›.left, ‹Divides b' n›⟩
        grind [rp.sorted]

    let x := PrimeDecomp.mk n out (by omega) hOutProd hOutPrime hOutSorted
    exact ⟨x, rfl⟩

  private theorem tail_decomp
      (pd : PrimeDecomp)
      {head : Nat}
      {tail : List Nat}
      (h : pd.ps = head :: tail)
      : ∃ (pd' : PrimeDecomp), (pd'.ps = tail) := by
    have tailPos : tail.prod > 0 := ListUtils.prod_is_pos tail (fun n _ =>
      by grind [(pd.primes n (by grind)).left]
    )
    let newPD := PrimeDecomp.mk
      tail.prod
      tail
      tailPos
      rfl
      (fun x _ => pd.primes x (by grind))
      (h ▸ pd.sorted).tail
    exact ⟨newPD, rfl⟩

  theorem mem_if_divides
      (pd : PrimeDecomp)
      {p : Nat}
      (h1 : Prime p)
      (h2 : Divides p pd.n)
      : p ∈ pd.ps := by
    cases hPd : pd.ps

    -- In this case, pd.ps = [], so we are showing a contradiction.
    have : pd.n = 1 := by grind [pd.prod]
    rw [this] at h2
    let ⟨x, _, hx⟩ := h2
    have : p = 1 := by cases x <;> grind
    have : p > 1 := h1.left
    grind

    -- In this case, pd.ps is non-empty, so there's a head :: tail
    next head tail =>
      have : head ∈ pd.ps := by grind
      have : head > 1 := (pd.primes head this).left
      have : head > 0 := by omega

      have nPos : tail.prod > 0 := ListUtils.prod_is_pos tail (fun n _ =>
        by grind [(pd.primes n (by grind)).left]
      )
      have : Divides p (head * tail.prod) := by grind [pd.prod]
      cases prime_product_unsplittable ⟨by assumption, by assumption⟩ h1 this
      · have : p = head := divides_primes_eq h1 (by grind [pd.primes]) ‹Divides p head›
        grind
      · let ⟨newPD, hEq⟩ := pd.tail_decomp hPd
        have : newPD.n < pd.n := by
          rw [← newPD.prod, hEq]
          rw [← pd.prod, hPd]
          simp
          exact (Nat.lt_mul_iff_one_lt_left ‹tail.prod > 0›).mpr ‹head > 1›
        have : p ∈ newPD.ps := mem_if_divides newPD h1 (by grind [newPD.prod])
        grind
  termination_by pd.n

  theorem gt_one_if_nonempty (pd : PrimeDecomp) (h : pd.ps ≠ []) : pd.n > 1 := by
    cases hPd : pd.ps
    contradiction
    next head tail =>
      have : pd.n = head * tail.prod := by grind [pd.prod]
      rw [this]
      have : head > 1 := (pd.primes head (by grind)).left
      have : tail.prod ≥ 1 := ListUtils.prod_is_pos tail (fun x hx => by
        have : x ∈ pd.ps := by grind
        grind [(pd.primes x this).left]
      )
      have : 0 < tail.prod := by omega
      simp
      match hTP : tail.prod with
      | 0 => grind
      | 1 => grind
      | (n + 1 + 1) => grind

  private theorem diff_head_diff_n
      (pd1 pd2 : PrimeDecomp)
      (head1 head2 : Nat)
      (tail1 tail2 : List Nat)
      (h1 : pd1.ps = head1 :: tail1)
      (h2 : pd2.ps = head2 :: tail2)
      (hne : head1 ≠ head2)
      : pd1.n ≠ pd2.n := by
    by_cases head1 < head2
    · false_or_by_contra
      have heq : pd1.n = pd2.n := by assumption
      have : Prime head1 := by grind [pd1.primes]
      have : Divides head1 pd1.n := divides_if_mem pd1 (by grind)
      have : Divides head1 pd2.n := heq ▸ this
      have : head1 ∈ pd2.ps := mem_if_divides pd2 (by grind [pd1.primes]) this
      have : head2 ≤ head1 := pd2.sorted.first_le_rest h2 head1 this
      grind
    · -- Show the symmetrical case using recursion
      have : head2 < head1 := by grind
      have := diff_head_diff_n pd2 pd1 head2 head1 tail2 tail1 h2 h1 (by grind)
      grind
  termination_by head1

  theorem unique (pd1 pd2 : PrimeDecomp) (h : pd1.n = pd2.n) : pd1.ps = pd2.ps := by
    cases hPd1 : pd1.ps

    -- pd1 is empty
    cases hPd2 : pd2.ps
    · -- both pd1 and pd2 are empty
      grind
    · -- pd1 is empty but pd2 is not
      have : pd2.n > 1 := gt_one_if_nonempty pd2 (by grind)
      grind [pd1.prod]

    -- pd1 is non-empty
    next head1 tail1 =>
      cases hPd2 : pd2.ps

      -- pd2 is empty while pd1 is non-empty
      have : pd1.n > 1 := gt_one_if_nonempty pd1 (by grind)
      grind [pd2.prod]

      -- Both pd1 and pd2 are non-empty
      next head2 tail2 =>
        have : head1 = head2 := by
          false_or_by_contra
          grind [diff_head_diff_n]

        -- Recursive case where the first elements match.
        let ⟨newPD1, hsplit1⟩ := pd1.tail_decomp hPd1
        let ⟨newPD2, hsplit2⟩ := pd2.tail_decomp hPd2
        have : pd1.n = head1 * newPD1.n := by grind [newPD1.prod, pd1.prod]
        have : pd2.n = head2 * newPD2.n := by grind [newPD2.prod, pd2.prod]
        have : 1 < head1 := by grind [(pd1.primes head1 (by grind)).left]
        have : 0 < head1 := by omega
        have hRec : newPD1.n = newPD2.n := by grind [Nat.eq_of_mul_eq_mul_left]
        rw [‹head1 = head2›, ← hsplit1, ← hsplit2]
        simp

        -- Prove termination condition for recursion
        have : newPD1.n < pd1.n := by
          rw [‹pd1.n = head1 * newPD1.n›]
          match h : head1 with
          | 0 => grind
          | 1 => grind
          | n + 1 + 1 => grind [newPD1.positive]

        exact unique newPD1 newPD2 hRec
  termination_by pd1.n

end PrimeDecomp

def euclid_algorithm (a b : Nat) : Nat :=
  if a < b then
    euclid_algorithm b a
  else
    if _ : b = 0 then
      a
    else
      have : a % b < b := Nat.mod_lt a (show b > 0 by omega)
      euclid_algorithm b (a % b)
termination_by b

private theorem euclid_algorithm_symm (a b : Nat) : euclid_algorithm a b = euclid_algorithm b a := by
  by_cases a = b
  · rw [‹a = b›]
  · by_cases comp : a < b
    · conv =>
        lhs
        unfold euclid_algorithm
      simp [comp]
    · conv =>
        rhs
        unfold euclid_algorithm
      simp [show b < a by omega]

private theorem euclid_algorithm_pos {a b : Nat} (h : a > 0 ∨ b > 0) : euclid_algorithm a b > 0 := by
  unfold euclid_algorithm
  by_cases hlt : a < b
  · simp [hlt]
    exact euclid_algorithm_pos h.symm
  · simp [hlt]
    by_cases hb : b = 0
    · simp [hb]
      simp [(show 0 < a by omega)]
    · simp [hb]
      have : a % b < b := Nat.mod_lt a (show 0 < b by omega)
      exact euclid_algorithm_pos (by omega)

private theorem mod_division {x a b : Nat} (h1 : Divides x b) (h2 : Divides x (a % b)) : Divides x a := by
  by_cases hx0 : x = 0
  -- In this case, b must be zero, and (a % b) must be zero.
  have : b = 0 := zero_divides_only_zero (hx0 ▸ h1)
  have : a % b = 0 := zero_divides_only_zero (hx0 ▸ h2)
  have : a = 0 := by grind
  rw [this]
  exact everything_divides_zero

  -- Other case: we have ruled out that x is 0.
  have : 0 < x := by omega

  let ⟨rb, rBBound, hb⟩ := h1
  let ⟨ra, rABound, ha⟩ := h2
  let q := a / b
  have : a = q * (x * rb) + x * ra := by
    simp [hb, ha]
    grind [Nat.mod_add_div]
  let r := q * rb + ra
  have : x * r = a := by grind
  have : r ≤ a := by cases x <;> grind
  constructor
  trivial

private theorem mod_shares_common_divisor
    {x a b : Nat}
    (h : CommonDivisor x a b)
    : CommonDivisor x b (a % b) := by
  let ⟨ha, hb⟩ := h
  constructor
  exact hb

  by_cases hx0 : x = 0
  -- In this case, b and a must be zero
  have : b = 0 := zero_divides_only_zero (hx0 ▸ hb)
  have : a = 0 := zero_divides_only_zero (hx0 ▸ ha)
  rw [this]
  exact everything_divides_zero

  -- Other case: we have ruled out that x is 0.
  have : 0 < x := by omega

  let ⟨ra, rABound, ha⟩ := ha
  let ⟨rb, rBBound, hb⟩ := hb
  let q := a / b
  have : x * ra - x * q * rb = (a % b) := by
    simp [ha]
    grind [Nat.mod_add_div]
  have : x * (ra - q * rb) = (a % b) := by grind [Nat.mul_sub]
  let r := ra - q * rb
  have bound : r ≤ a % b := by cases x <;> grind
  have eq : x * r = a % b := by grind
  exact ⟨r, bound, eq⟩

private theorem euclid_algorithm_divides (a b : Nat) : CommonDivisor (euclid_algorithm a b) a b := by
  by_cases h : a < b
  · unfold euclid_algorithm
    simp [h]
    have h1 : CommonDivisor (euclid_algorithm b a) b a := euclid_algorithm_divides b a
    exact ⟨h1.right, h1.left⟩
  · unfold euclid_algorithm
    simp [h]
    by_cases h1 : b = 0
    · simp [h1]
      constructor
      grind [self_divides_self]
      exact everything_divides_zero
    · simp [h1]
      have : a % b < b := Nat.mod_lt a (show b > 0 by omega)
      have ⟨db, daModB⟩ := euclid_algorithm_divides b (a % b)
      let x := euclid_algorithm b (a % b)
      exact ⟨mod_division db daModB, by trivial⟩

private theorem euclid_algorithm_preserves_cd
    {x a b : Nat}
    (h : CommonDivisor x a b)
    : Divides x (euclid_algorithm a b) := by
  unfold euclid_algorithm
  by_cases hAb : a < b
  · simp [hAb]
    have hRev : CommonDivisor x b a := by grind [CommonDivisor]
    exact euclid_algorithm_preserves_cd hRev
  · simp [hAb]
    by_cases h1 : b = 0
    · simp [h1]
      exact h.left
    · simp [h1]
      have : a % b < b := Nat.mod_lt a (by omega) -- Termination condition
      exact euclid_algorithm_preserves_cd (mod_shares_common_divisor h)
termination_by b

theorem euclid_algorithm_gcd
    (a b : Nat)
    (positive : a > 0 ∨ b > 0)
    : GCD (euclid_algorithm a b) a b := by
  constructor
  exact euclid_algorithm_divides a b
  intro n hn
  have hDiv : Divides n (euclid_algorithm a b) := euclid_algorithm_preserves_cd hn
  exact divisor_le_dividend hDiv (euclid_algorithm_pos positive)
