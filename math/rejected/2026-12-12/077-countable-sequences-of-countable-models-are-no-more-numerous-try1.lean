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
/-- If a complete theory in a countable language has uncountably many countable
models up to isomorphism, then countable sequences of such isomorphism classes
are exactly as numerous as the classes themselves. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      Cardinal.aleph0 < Cardinal.mk (CountableModelClasses T) →
      Cardinal.mk (ℕ → CountableModelClasses T) = Cardinal.mk (CountableModelClasses T)

-- @@ Proof
theorem continuum_of_uncountable (h : Hypothesis)
    (L : FirstOrder.Language.{0, 0}) [inst : Countable L.Symbols] (T : L.Theory)
    (hT : T.IsComplete)
    (hlt : Cardinal.aleph0 < Cardinal.mk (CountableModelClasses T)) :
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum := by
  rcases @h L inst T hT with h1 | h2
  · exact absurd h1 (not_le.mpr hlt)
  · exact h2

theorem main : Hypothesis → Result := by
  intro h L inst T hT hlt
  have h2 : Cardinal.mk (CountableModelClasses T) = Cardinal.continuum :=
    @continuum_of_uncountable h L inst T hT hlt
  rw [Cardinal.mk_arrow, h2]
  simp [Cardinal.continuum_power_aleph0]
