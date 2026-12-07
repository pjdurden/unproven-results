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
/-- Any two complete countable theories with uncountably many countable models
(up to isomorphism) have equinumerous sets of isomorphism classes of countable models. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (L' : FirstOrder.Language.{0, 0}) [Countable L'.Symbols] (T' : L'.Theory),
    T.IsComplete → T'.IsComplete →
    ¬ Countable (CountableModelClasses T) →
    ¬ Countable (CountableModelClasses T') →
    Nonempty (CountableModelClasses T ≃ CountableModelClasses T')

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h L hL T L' hL' T' hT hT' hc hc'
  have e1 : Cardinal.mk (CountableModelClasses T) = Cardinal.continuum :=
    (@h L hL T hT).resolve_left (fun hle => hc (Cardinal.mk_le_aleph0_iff.mp hle))
  have e2 : Cardinal.mk (CountableModelClasses T') = Cardinal.continuum :=
    (@h L' hL' T' hT').resolve_left (fun hle => hc' (Cardinal.mk_le_aleph0_iff.mp hle))
  exact Cardinal.eq.mp (e1.trans e2.symm)
