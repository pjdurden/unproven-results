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

/-- `x` is periodic both for doubling and for tripling on the circle. -/
def CommonPeriodic (x : UnitAddCircle) : Prop :=
  (∃ m : ℕ, 0 < m ∧ (timesN 2)^[m] x = x) ∧ (∃ m : ℕ, 0 < m ∧ (timesN 3)^[m] x = x)

def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ → μ ≠ volume →
    ∀ᵐ x ∂μ, CommonPeriodic x

-- @@ Proof
open MeasureTheory

lemma atom_periodic {f : UnitAddCircle → UnitAddCircle} {μ : Measure UnitAddCircle}
    [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) {x : UnitAddCircle}
    (hx : μ {x} ≠ 0) : ∃ m : ℕ, 0 < m ∧ f^[m] x = x := by
  obtain ⟨y, hy, m, hm, hmy⟩ :=
    hf.conservative.exists_mem_iterate_mem
      (measurableSet_singleton x).nullMeasurableSet hx
  rw [Set.mem_singleton_iff] at hy hmy
  subst hy
  exact ⟨m, Nat.pos_of_ne_zero hm, hmy⟩

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro μ hμ h2 h3 herg hne
  have := hμ
  rcases H μ hμ h2 h3 herg with h | ⟨F, hF⟩
  · exact absurd h hne
  have hF' : ∀ᵐ x ∂μ, x ∈ (F : Set UnitAddCircle) := mem_ae_iff.mpr hF
  have hat : ∀ᵐ x ∂μ, ∀ y ∈ F, x = y → μ {y} ≠ 0 := by
    apply (Filter.eventually_all_finset F).2
    intro y _
    show ∀ᵐ x ∂μ, x = y → μ {y} ≠ 0
    by_cases hy : μ {y} = 0
    · have hc : ∀ᵐ x ∂μ, x ≠ y := by
        rw [ae_iff]
        refine measure_mono_null ?_ hy
        intro a ha
        simpa using ha
      filter_upwards [hc] with x hx hxy
      exact absurd hxy hx
    · filter_upwards with x _ using hy
  filter_upwards [hF', hat] with x hxF hxat
  have hx0 : μ {x} ≠ 0 := hxat x (Finset.mem_coe.mp hxF) rfl
  exact And.intro (atom_periodic h2 hx0) (atom_periodic h3 hx0)
