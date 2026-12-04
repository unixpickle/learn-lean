open Classical

variable {α : Type} {p q : α → Prop}
variable {r : Prop}

example : (∃ _ : α, r) → r := by
  intro he
  let ⟨_, hx⟩ := he
  exact hx

example (a : α) : r → (∃ _ : α, r) := fun r => ⟨a, r⟩

example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := Iff.intro
  (fun (existence : ∃ x, p x ∧ r) =>
    let ⟨x, px, r⟩ := existence
    ⟨⟨x, px⟩, r⟩)
  (fun (andExistence : (∃ x, p x) ∧ r) =>
    let ⟨⟨x, hx⟩, r⟩ := andExistence
    ⟨x, ⟨hx, r⟩⟩)

example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := Iff.intro
  (fun (existsOr : ∃ x, p x ∨ q x) =>
    let ⟨x, orClause⟩ := existsOr
    match orClause with
    | Or.inl hp => Or.inl ⟨x, hp⟩
    | Or.inr hq => Or.inr ⟨x, hq⟩)
  (fun (orExists : (∃ x, p x) ∨ (∃ x, q x)) =>
    match orExists with
    | Or.inl ep =>
      let ⟨x, hp⟩ := ep
      ⟨x, Or.inl hp⟩
    | Or.inr eq =>
      let ⟨x, hq⟩ := eq
      ⟨x, Or.inr hq⟩)

theorem allImpliesNotExistFalse (h : (∀ x, p x)) : ¬ (∃ x, ¬ p x) :=
  fun falseExistence =>
    let ⟨x, hNotPx⟩ := falseExistence
    hNotPx (h x)

-- TODO: can this be done without classical logic?
theorem notExistsNotImpliesAll : ¬ (∃ x, ¬ p x) → (∀ x, p x) :=
  fun (notExistsFunc) =>
    fun (x) =>
      (em (p x)).by_cases
        (fun (hx) => hx)
        (fun (hx) => False.elim (notExistsFunc ⟨x, hx⟩))

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := Iff.intro allImpliesNotExistFalse notExistsNotImpliesAll

theorem existsImpliesNotAllFalse : (∃ x, p x) → ¬ (∀ x, ¬ p x) := by
  intro he
  let ⟨x, hx⟩ := he
  exact (fun (hAll) => (hAll x) hx)

-- TODO: cleanup at least one byContradiction
theorem notAllFalseImpliesExists : ¬ (∀ x, ¬ p x) → (∃ x, p x) := fun (notAll) =>
  byContradiction (fun (doesNotExist) =>
    have allXFalse : (∀ x, ¬ p x) := fun (x) => byContradiction (fun (hx) => doesNotExist ⟨x, not_not.mp hx⟩)
    notAll allXFalse
  )

example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := Iff.intro existsImpliesNotAllFalse notAllFalseImpliesExists

theorem notExistsImpliesAllNot : (¬ ∃ x, p x) → (∀ x, ¬ p x) := fun (notExists) =>
  fun (x) =>
    fun (h) =>
      notExists ⟨x, h⟩

theorem allNotImpliesNotExists : (∀ x, ¬ p x) → (¬ ∃ x, p x) := fun (forAllNot) =>
  fun (existsClaim) =>
    let ⟨x, hx⟩ := existsClaim
    (forAllNot x) hx

example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := Iff.intro notExistsImpliesAllNot allNotImpliesNotExists

theorem notForAllImpliesExistsNot : (¬ ∀ x, p x) → (∃ x, ¬ p x) := fun (notAll) =>
  byContradiction (fun (notE : ¬ ∃ x, ¬ p x) =>
      have forAllTrue : ∀ x, p x :=
        fun (x) => byContradiction fun (hx) => notE ⟨x, hx⟩
      False.elim (notAll forAllTrue))

theorem existsNotImpliesNotForAll : (∃ x, ¬ p x) → (¬ ∀ x, p x) := fun (existsNot) =>
  fun (allTrue) =>
    let ⟨x, hx⟩ := existsNot
    hx (allTrue x)

example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := Iff.intro notForAllImpliesExistsNot existsNotImpliesNotForAll

example : (∀ x, p x → r) ↔ (∃ x, p x) → r := Iff.intro
  (fun (forAll) => fun (existence) =>
    let ⟨x, hx⟩ := existence
    (forAll x) hx)
  (fun (existsImplies) => fun (x) =>
    fun (hx) => existsImplies ⟨x, hx⟩)

example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := Iff.intro
  (fun (existsAnImplication) =>
    let ⟨x, hx⟩ := existsAnImplication
    fun (allHold) => (hx (allHold x)))
  (fun (forAllImplies) =>
    (em (∀ x, p x)).by_cases
      (fun (allHold) => ⟨a, fun(_) => forAllImplies allHold⟩)
      (fun (notAllHold : ¬ ∀ x, p x) =>
        have h1 : ∃ x, ¬ p x := notForAllImpliesExistsNot notAllHold
        let ⟨x, hNotX⟩ := h1
        ⟨x, fun (hx) => False.elim (hNotX hx)⟩))

example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := Iff.intro
  (fun (existsImplies) =>
    let ⟨x, hx⟩ := existsImplies
    fun (hr) => ⟨x, hx hr⟩)
  (fun (impliesExists : r → ∃ x, p x) =>
    (em r).by_cases
      (fun (hr : r) =>
        let ⟨x,  hx⟩ := impliesExists hr
        ⟨x, fun (_) => hx⟩)
      (fun (hNotR : ¬ r) =>
        ⟨a, fun (hr : r) => False.elim (hNotR hr)⟩))


-- Other problems from the page https://leanprover.github.io/theorem_proving_in_lean4/Quantifiers-and-Equality/#quantifiers-and-equality

variable (men : Type) (barber : men)
variable (shaves : men → men → Prop)

example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
  (em (shaves barber barber)).by_cases
    (fun (hbb) => ((h barber).mp hbb) hbb)
    (fun (hbb) => hbb ((h barber).mpr hbb))
