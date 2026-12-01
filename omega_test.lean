variable (n: Nat)
variable (p: Nat → Prop)

-- First draft looks pretty gnarly and uses classical reasoning
open Classical in
example (h1 : ∀ x < n, p x) (h2 : p n) (h3 : p (n + 1)) : ∀ x < n+2, p x := by
  intro x hx
  apply (em (x < n)).by_cases
  · exact h1 x
  · apply (em (x < n + 1)).by_cases
    · intros -- take in both [x < n + 1] and [not (x < n)]
      have : x = n := by omega
      simp [this]
      exact h2
    · intros
      have : x = n + 1 := by omega
      simp [this]
      exact h3

example (h1 : ∀ x < n, p x) (h2 : p n) (h3 : p (n + 1)) : ∀ x < n+2, p x := by
  intro x hx
  by_cases x < n
  · exact h1 x ‹x < n›
  · by_cases x < n + 1
    · exact (show x = n by omega) ▸ h2
    · exact (show x = n + 1 by omega) ▸ h3
