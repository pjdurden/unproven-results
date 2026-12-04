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
/-- Any complete theory (countable language) with uncountably many countable models,
counted up to isomorphism, has at least as many as any other complete theory in a
countable language: the model classes of the other theory inject into its own. -/
def Result : Prop :=
  ∀ (L₁ : FirstOrder.Language.{0, 0}) [Countable L₁.Symbols] (T₁ : L₁.Theory)
    (L₂ : FirstOrder.Language.{0, 0}) [Countable L₂.Symbols] (T₂ : L₂.Theory),
    T₁.IsComplete → T₂.IsComplete →
    Cardinal.aleph0 < Cardinal.mk (CountableModelClasses T₁) →
    Nonempty (CountableModelClasses T₂ ↪ CountableModelClasses T₁)

-- @@ Proof
theorem count_eq_continuum_of_uncountable (h : Hypothesis)
    (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (hT : T.IsComplete)
    (hlt : Cardinal.aleph0 < Cardinal.mk (CountableModelClasses T)) :
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum := by
  rcases h L T hT with h' | h'
  · exact absurd h' (not_le.mpr hlt)
  · exact h'

theorem count_le_continuum (h : Hypothesis)
    (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (hT : T.IsComplete) :
    Cardinal.mk (CountableModelClasses T) ≤ Cardinal.continuum := by
  rcases h L T hT with h' | h'
  · exact h'.trans Cardinal.aleph0_le_continuum
  · exact h'.le

theorem main : Hypothesis → Result := by
  intro h L₁ i₁ T₁ L₂ i₂ T₂ h₁ h₂ hlt
  have e₁ : Cardinal.mk (CountableModelClasses T₁) = Cardinal.continuum :=
    count_eq_continuum_of_uncountable h L₁ T₁ h₁ hlt
  have le₂ : Cardinal.mk (CountableModelClasses T₂) ≤
      Cardinal.mk (CountableModelClasses T₁) := by
    rw [e₁]
    exact count_le_continuum h L₂ T₂ h₂
  exact (Cardinal.le_def _ _).mp le₂
