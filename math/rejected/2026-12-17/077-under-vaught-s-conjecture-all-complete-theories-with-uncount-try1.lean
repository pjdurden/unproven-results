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
open FirstOrder FirstOrder.Language in
def Result : Prop :=
  ∀ (L₁ : FirstOrder.Language.{0, 0}) [Countable L₁.Symbols] (T₁ : L₁.Theory)
    (L₂ : FirstOrder.Language.{0, 0}) [Countable L₂.Symbols] (T₂ : L₂.Theory),
    T₁.IsComplete → T₂.IsComplete →
    ¬ Countable (CountableModelClasses T₁) → ¬ Countable (CountableModelClasses T₂) →
      Nonempty (CountableModelClasses T₁ ≃ CountableModelClasses T₂) ∧
      Nonempty (Set ℕ ↪ CountableModelClasses T₁)

-- @@ Proof
theorem uncountable_classes_eq_continuum (h : Hypothesis)
    (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (hT : T.IsComplete) (hu : ¬ Countable (CountableModelClasses T)) :
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum := by
  unfold Hypothesis at h
  rcases h L T hT with h1 | h1
  · exact absurd (Cardinal.mk_le_aleph0_iff.mp h1) hu
  · exact h1

theorem main : Hypothesis → Result := by
  intro h
  unfold Result
  intro L₁ _ T₁ L₂ _ T₂ hc₁ hc₂ hu₁ hu₂
  have e₁ := uncountable_classes_eq_continuum h L₁ T₁ hc₁ hu₁
  have e₂ := uncountable_classes_eq_continuum h L₂ T₂ hc₂ hu₂
  refine ⟨Cardinal.eq.mp (e₁.trans e₂.symm), ?_⟩
  have hS : Cardinal.mk (Set ℕ) = Cardinal.continuum := by
    rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  have hL : Cardinal.lift.{1} (Cardinal.mk (Set ℕ)) =
      Cardinal.lift.{0} (Cardinal.mk (CountableModelClasses T₁)) := by
    rw [hS, Cardinal.lift_continuum, Cardinal.lift_uzero, e₁]
  obtain ⟨f⟩ := Cardinal.lift_mk_eq'.mp hL
  exact ⟨f.toEmbedding⟩
