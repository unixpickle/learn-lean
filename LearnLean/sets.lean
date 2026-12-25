variable {V : Type}

def Unique {t : Type} : List t →  Prop
  | [] => True
  | x :: xs => ¬ (x ∈ xs) ∧ Unique xs

def UniqueList (t : Type) := {l : List t // Unique l}

namespace UniqueList

  variable {t : Type}

  def contains [BEq t] (u : UniqueList t) (x : t) : Bool := u.val.contains x

  instance : Membership t (UniqueList t) where
    mem u x := x ∈ u.val

  def equiv (l1 l2 : UniqueList t) : Prop := ∀ x, x ∈ l1 ↔ x ∈ l2

  -- I'm not sure exactly when an Equivalence is useful, but I implemented
  -- it mostly as an exercise.
  theorem eqv : Equivalence (α := UniqueList t) (equiv) := by
    constructor
    · -- Reflexive
      intro l
      unfold equiv
      intro x
      constructor
      intro x
      trivial
      intro x
      trivial
    · -- Symmetric
      intro l1 l2 eq
      unfold equiv
      intro x
      exact ⟨(eq x).mpr, (eq x).mp⟩
    · -- Transitive
      intro l1 l2 l3 eq1 eq2
      intro x
      constructor
      · intro inL1
        have inL2 : x ∈ l2 := (eq1 x).mp inL1
        exact (eq2 x).mp inL2
      · intro inL3
        have inL2 : x ∈ l2 := (eq2 x).mpr inL3
        exact (eq1 x).mpr inL2

end UniqueList

def Set (t : Type) := Quot (α := UniqueList t) UniqueList.equiv

instance {t : Type} : Membership t (Set t) where
  mem s x := Quot.lift
    (fun (l : UniqueList t) => x ∈ l)
    (fun _ _ (h) => propext (h x))
    s

namespace Set

  def contains {t : Type} [BEq t] [LawfulBEq t] (s : Set t) (x : t) : Bool :=
    Quot.lift
      (fun (l : UniqueList t) => l.contains x)
      (fun l1 l2 (h) => by
        by_cases hIn : x ∈ l1
        · have : x ∈ l1.val := by trivial
          have : x ∈ l2.val := (h x).mp hIn
          grind [UniqueList.contains]
        · have : ¬ (x ∈ l1.val) := by trivial
          have : ¬ (x ∈ l2.val) := by
            false_or_by_contra
            have := (h x).mpr ‹x ∈ l2.val›
            contradiction
          grind [UniqueList.contains]
      )
      s

end Set

structure Graph
