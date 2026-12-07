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

def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ → (∀ x : UnitAddCircle, μ {x} = 0) →
    ∀ n : ℕ, 2 ≤ n → Ergodic (timesN n) μ

-- @@ Proof
open MeasureTheory

theorem main : Hypothesis → Result := by
  intro H μ hP h2 h3 hE hatom n hn
  rcases H μ hP h2 h3 hE with hvol | ⟨F, hF⟩
  · subst hvol
    exact AddCircle.ergodic_nsmul (T := (1 : ℝ)) (by omega)
  · exfalso
    have h0 : μ (F : Set UnitAddCircle) = 0 := by
      rw [← Set.biUnion_of_singleton (F : Set UnitAddCircle)]
      exact (measure_biUnion_null_iff F.finite_toSet.countable).2 (fun x _ => hatom x)
    have h1 : μ Set.univ ≤ μ (F : Set UnitAddCircle) + μ ((F : Set UnitAddCircle)ᶜ) := by
      rw [← Set.union_compl_self (F : Set UnitAddCircle)]
      exact measure_union_le _ _
    rw [h0, hF, add_zero, measure_univ] at h1
    exact absurd (le_zero_iff.mp h1) one_ne_zero
