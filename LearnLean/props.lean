set_option linter.unusedVariables false
---
variable {p : Prop}
variable {q : Prop}

theorem t1 : p → (q → p) := fun hp : p => fun hq : q => hp
theorem t1_alt : p → q → p := fun (hp : p) (hq: q) => hp

#print t1_alt

theorem t2 : (p → q) → p → q := fun hpq => fun hp : p => hpq hp

variable {r s : Prop}
theorem compose (h1 : p → q) (h2 : q → r) (h3: p) : r :=
  show r from h2 (h1 h3)

#check ¬p → p ↔ True

theorem uncurry₁ : p → q → p ∧ q := fun (hp : p) (hq : q) => And.intro hp hq
theorem uncurry₂ (hp: p) (hq: q): p ∧ q := And.intro hp hq
theorem foo : @uncurry₁ = @uncurry₂ := rfl

#check (@uncurry₁)
#check (@uncurry₂)

example (h : p ∧ q) : q ∧ p := ⟨h.right, h.left⟩

example (h : p ∨ q) : q ∨ p :=
  Or.elim h (fun hp: p => Or.inr hp) (fun hq: q => Or.inl hq)

example (hpq : p → q) (hnq : ¬q) : ¬p :=
  fun (hp: p) => hnq (hpq hp)

theorem and_swap : p ∧ q ↔ q ∧ p :=
  ⟨
    fun (hpq: p ∧ q) => ⟨hpq.right, hpq.left⟩,
    fun (hpq: q ∧ p) => ⟨hpq.right, hpq.left⟩
  ⟩

#check @and_swap p q

example (h: p ∧ q) : q ∧ p := Iff.mp (@and_swap p q) h

namespace Classical
  -- Simple proof that not not p is equivalent to p
  theorem dne {p : Prop} (h : ¬¬p) : p :=
    (em p).elim
      (fun pTrue => pTrue)
      -- (fun pFalse => False.elim (h pFalse))
      (fun pFalse => absurd pFalse h)

  -- How about the reverse: p is equivalent to not not p
  -- theorem notnot {p: Prop} (h: p) : (p → False) → False :=
  theorem notnot {p: Prop} (h: p) : ¬¬p :=
    fun (hf) => hf h

  example (h : ¬(p ∧ q)) : ¬p ∨ ¬q :=
    (em p).elim
      (fun pTrue => (em q).elim
        (fun qTrue => absurd ⟨pTrue, qTrue⟩ h)
        (fun qFalse => Or.inr qFalse)
        )
      (fun pFalse => Or.inl pFalse)

  example (h : ¬(p ∧ q)) : ¬p ∨ ¬q :=
    byCases
      (fun pTrue =>
        byCases
          (fun qTrue => absurd ⟨pTrue, qTrue⟩ h)
          (fun qFalse => Or.inr qFalse)
      )
      (fun pFalse => Or.inl pFalse)
end Classical
