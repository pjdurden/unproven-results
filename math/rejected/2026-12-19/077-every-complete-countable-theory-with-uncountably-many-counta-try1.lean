-- @@ Hyp
open FirstOrder FirstOrder.Language in
/-- Countable models (carrier in `Type 0`) of a theory `T`. -/
def CountableModel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  {M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T // Countable M}

open FirstOrder FirstOrder.Language in
/-- Isomorphism of countable models, as L-structures. -/
def CountableModelIsoRel {L : FirstOrder.Language.{0, 0}} (T : L.Theory)
    (M N : CountableModel T) : Prop :=
  Nonempty (M.1 ≃[L] N.1)

/-- Isomorphism classes of countable models of `T`. (`Quot` of an equivalence
relation is the usual quotient.) -/
def CountableModelClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  Quot (CountableModelIsoRel T)

/-- Vaught's conjecture: a complete first-order theory in a countable language has
either at most countably many or exactly continuum many countable models, counted
up to isomorphism. -/
def Hypothesis : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Stmt
/-- Any two complete theories in countable languages that both have uncountably
many countable models (up to isomorphism) have equinumerous sets of
isomorphism classes of countable models. -/
def Result : Prop :=
  ∀ (L₁ L₂ : FirstOrder.Language.{0, 0}) [Countable L₁.Symbols] [Countable L₂.Symbols]
    (T₁ : L₁.Theory) (T₂ : L₂.Theory),
    T₁.IsComplete → T₂.IsComplete →
    ¬ Countable (CountableModelClasses T₁) →
    ¬ Countable (CountableModelClasses T₂) →
    Nonempty (CountableModelClasses T₁ ≃ CountableModelClasses T₂)

-- @@ Proof
theorem classes_eq_continuum (h : Hypothesis) (L : FirstOrder.Language.{0, 0})
    [Countable L.Symbols] (T : L.Theory) (hT : T.IsComplete)
    (hu : ¬ Countable (CountableModelClasses T)) :
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum := by
  rcases h L T hT with h1 | h1
  · exact absurd (Cardinal.mk_le_aleph0_iff.mp h1) hu
  · exact h1

theorem main : Hypothesis → Result := by
  intro h L₁ L₂ i₁ i₂ T₁ T₂ hT₁ hT₂ hu₁ hu₂
  have e₁ := classes_eq_continuum h L₁ T₁ hT₁ hu₁
  have e₂ := classes_eq_continuum h L₂ T₂ hT₂ hu₂
  exact Cardinal.eq.mp (e₁.trans e₂.symm)
