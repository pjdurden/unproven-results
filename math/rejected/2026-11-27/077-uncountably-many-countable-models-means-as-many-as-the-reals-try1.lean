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
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete → Uncountable (CountableModelClasses T) →
      Nonempty (CountableModelClasses T ≃ ℝ) ∧
      Nonempty ((ℕ → CountableModelClasses T) ≃ CountableModelClasses T)

-- @@ Proof
theorem equiv_real_of_mk {α : Type 1} (h : Cardinal.mk α = Cardinal.continuum) :
    Nonempty (α ≃ ℝ) := by
  apply Cardinal.lift_mk_eq'.mp
  first
    | (rw [Cardinal.lift_uzero, Cardinal.mk_real, Cardinal.lift_continuum]; exact h)
    | simpa [Cardinal.mk_real] using h
    | simp [Cardinal.mk_real, h]

theorem nat_arrow_real_equiv : Nonempty ((ℕ → ℝ) ≃ ℝ) := by
  apply Cardinal.eq.mp
  first
    | (rw [← Cardinal.power_def, Cardinal.mk_real, Cardinal.mk_nat,
        Cardinal.continuum_power_aleph0])
    | (rw [Cardinal.mk_arrow, Cardinal.mk_real, Cardinal.mk_nat]
       simp [Cardinal.continuum_power_aleph0])
    | simp [Cardinal.mk_real, Cardinal.continuum_power_aleph0]

theorem mk_eq_of_equiv_real {α : Type 1} (e : α ≃ ℝ) :
    Cardinal.mk α = Cardinal.continuum := by
  have h := Cardinal.lift_mk_eq'.mpr ⟨e⟩
  first
    | (rw [Cardinal.lift_uzero, Cardinal.mk_real, Cardinal.lift_continuum] at h; exact h)
    | simpa [Cardinal.mk_real] using h

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  unfold Result
  intro L hL T hT hU
  have hnot : ¬ Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 := by
    intro hle
    exact hU.not_countable (Cardinal.mk_le_aleph0_iff.mp hle)
  have hc := (hH L T hT).resolve_left hnot
  obtain ⟨e⟩ := equiv_real_of_mk hc
  obtain ⟨f⟩ := nat_arrow_real_equiv
  exact ⟨⟨e⟩, ⟨(Equiv.arrowCongr (Equiv.refl ℕ) e).trans (f.trans e.symm)⟩⟩

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result at hR
  unfold Hypothesis
  intro L hL T hT
  by_cases h : Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0
  · exact Or.inl h
  · right
    have hU : Uncountable (CountableModelClasses T) :=
      ⟨fun hc => h (Cardinal.mk_le_aleph0_iff.mpr hc)⟩
    obtain ⟨⟨e⟩, _⟩ := hR L T hT hU
    exact mk_eq_of_equiv_real e
