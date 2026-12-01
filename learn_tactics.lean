-- From tutorial but modified
example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro h
  cases h with
  | intro x px => exact ⟨x, Or.inl px⟩
example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro h
  cases h with
  | intro x px => exact ⟨_, Or.inl px⟩

example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro h
  cases h with
  | intro x px => exact Exists.intro _ (Or.inl px)

def swap_pair : α × β → β × α := by
  intro p
  cases p
  constructor
  repeat assumption

example : α × β → β × α := by
  intro p
  cases p
  exact ⟨‹β›, ‹α›⟩

def swap_sum : Sum α β → Sum β α := by
  intro p
  cases p
  . apply Sum.inr; assumption
  . apply Sum.inl; assumption

example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro
    | ⟨_, Or.inl _⟩ =>
      apply Or.inl; constructor <;> assumption
    | ⟨_, Or.inr _⟩ =>
      apply Or.inr; constructor <;> assumption
  . intro
    | Or.inl x =>
      cases x -- Introduce p and q into context
      apply And.intro ‹p›
      apply Or.inl ‹q›
    | Or.inr ⟨_, _⟩ =>
      constructor; assumption; apply Or.inr; assumption

-- Trying to repeatedly split conjuctions to get them into context
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro
    simp_all
  . intro h
    cases h -- If we don't split the OR into sub-goals, simp_all doesn't work
    all_goals simp_all


-- Example from tutorial:
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    cases h.right with
    | inl hq => exact Or.inl ⟨h.left, hq⟩
    | inr hr => exact Or.inr ⟨h.left, hr⟩
  . intro h
    cases h with
    | inl hpq => exact ⟨hpq.left, Or.inl hpq.right⟩
    | inr hpr => exact ⟨hpr.left, Or.inr hpr.right⟩

-- Let's rewrite it to be more clear
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro ⟨hp, (hor : q ∨ r)⟩
    cases hor with
    | inl hq => exact Or.inl ⟨hp, hq⟩
    | inr hr => exact Or.inr ⟨hp, hr⟩
  . intro (hor : (p ∧ q) ∨ (p ∧ r))
    exact match hor with
    | Or.inl ⟨hp, hq⟩ => ⟨hp, Or.inl hq⟩
    | Or.inr ⟨hp, hr⟩ => ⟨hp, Or.inr hr⟩

example (p q r : Prop) (hp : p) (hq : q) : (p ∨ r) ∧ (r ∨ q) := by
  constructor <;> first | apply Or.inl; assumption | apply Or.inr; assumption

def Tuple (α : Type) (n : Nat) :=
  { as : List α // as.length = n }

example (n : Nat) (h : n = 0) (t : Tuple α n) : Tuple α 0 := by
  exact h ▸ t
  --rw [h] at t
  --exact t

-- Trying to fix a broken example in the tutorial
/-
example (x y z : Nat) (p : Nat → Prop)
        (h₁ : p (1 * x + y)) (h₂ : p (x * z * 1))
        : p (y + 0 + x) ∧ p (z * x) := by
  simp at * <;> constructor <;> assumption
-/
example (x y z : Nat) (p : Nat → Prop)
        (h₁ : p (1 * x + y)) (h₂ : p (x * z * 1))
        : p (y + 0 + x) ∧ p (z * x) := by
  simp at * <;> constructor <;> (first | rw [Nat.add_comm] | rw [Nat.mul_comm]) <;> assumption

-- simp with commutativity chooses a canonical ordering; cool!
example (x y z : Nat) (p : Nat → Prop)
        (h₁ : p (1 * x + y)) (h₂ : p (x * z * 1))
        : p (y + 0 + x) ∧ p (z * x) := by
  simp [Nat.add_comm, Nat.mul_comm] at * <;> constructor <;> assumption

-- Now I get it, you need this for the example to compile:
-- attribute [local simp] Nat.mul_comm Nat.mul_assoc Nat.mul_left_comm
-- attribute [local simp] Nat.add_assoc Nat.add_comm Nat.add_left_comm

def f (x y z : Nat) : Nat :=
  match x, y, z with
  | 5, _, _ => y
  | _, 5, _ => y
  | _, _, 5 => y
  | _, _, _ => 1

-- Try to look at exactly what the contradictions are
example (x y z : Nat) : x ≠ 5 → y ≠ 5 → z ≠ 5 → z = w → f x y w = 1 := by
  intros
  simp [f]
  split
  . exact absurd (Eq.refl 5) ‹5 ≠ 5›
  . exact absurd (Eq.refl 5) ‹5 ≠ 5›
  . exact absurd (‹z = 5›) ‹z ≠ 5›
  . rfl

example (x y z w : Nat) :
    x ≠ 5 → y ≠ 5 → z ≠ 5 → z = w → f x y w = 1 := by
  intro hx hy hz hzw
  rw [←hzw]
  fun_cases f x y z
  · contradiction
  · contradiction
  · contradiction
  · rfl

-- Using cases with an existential
example (p q : Nat → Prop) (h : ∃ x, p x ∧ q x) : ∃ x, q x := by
  cases h
  cases ‹p _ ∧ q _›
  exists by assumption
