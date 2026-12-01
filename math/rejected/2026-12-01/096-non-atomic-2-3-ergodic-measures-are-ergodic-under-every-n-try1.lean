-- @@ Hyp
open MeasureTheory

/-- Multiplication by `n` on the circle `ℝ/ℤ` (as `UnitAddCircle = AddCircle 1`). -/
def timesN (n : ℕ) : UnitAddCircle → UnitAddCircle := fun x => n • x

/-- `μ` is ergodic for the joint ×2, ×3 action: every measurable set that is
invariant under both maps is null or conull. -/
def JointlyErgodic23 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 2 ⁻¹' s = s → timesN 3 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Furstenberg's ×2 ×3 conjecture: an ergodic Borel probability measure on the circle
that is invariant under ×2 and ×3 is either Lebesgue (Haar) measure or is supported
on a finite set. -/
def Hypothesis : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Stmt
open MeasureTheory

/-- Rigidity consequence: a non-atomic, jointly ×2,×3-ergodic invariant probability
measure on the circle is invariant and ergodic under multiplication by every `n ≥ 2`. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (∀ x : UnitAddCircle, μ {x} = 0) →
    ∀ n : ℕ, 2 ≤ n → Ergodic (timesN n) μ

-- @@ Proof
open MeasureTheory

theorem main : Hypothesis → Result := by
  intro hH μ hP h2 h3 hE hna n hn
  have := hP
  rcases hH μ hP h2 h3 hE with hμ | ⟨F, hF⟩
  · subst hμ
    exact AddCircle.ergodic_nsmul (T := 1) (by omega)
  · exfalso
    have : NullSingletonClass μ := ⟨hna⟩
    have h0 : μ (F : Set UnitAddCircle) = 0 := F.finite_toSet.measure_zero μ
    have h1 : μ ((F : Set UnitAddCircle) ∪ (F : Set UnitAddCircle)ᶜ)
        ≤ μ (F : Set UnitAddCircle) + μ ((F : Set UnitAddCircle)ᶜ) :=
      measure_union_le _ _
    rw [Set.union_compl_self, measure_univ, h0, hF, add_zero] at h1
    simp at h1
