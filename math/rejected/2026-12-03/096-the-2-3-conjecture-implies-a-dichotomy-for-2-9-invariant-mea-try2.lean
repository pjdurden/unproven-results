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

/-- `μ` is ergodic for the joint ×2, ×9 action. -/
def JointlyErgodic29 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 2 ⁻¹' s = s → timesN 9 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Every jointly ergodic ×2,×9-invariant probability measure on the circle either has
density at most 2 with respect to Lebesgue measure, or is supported on a finite set. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 9) μ μ →
    JointlyErgodic29 μ →
    ((∀ s : Set UnitAddCircle, MeasurableSet s → μ s ≤ 2 * volume s) ∨
      ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Proof
open MeasureTheory

lemma timesN_measurable' (n : ℕ) : Measurable (timesN n) := by
  unfold timesN
  exact (continuous_nsmul n).measurable

lemma timesN_comp' (a b : ℕ) : timesN a ∘ timesN b = timesN (a * b) := by
  funext x
  show a • (b • x) = (a * b) • x
  exact smul_smul a b x

theorem main : Hypothesis → Result := by
  intro H μ hμ h2 h9 herg
  have m2 : Measurable (timesN 2) := timesN_measurable' 2
  have m3 : Measurable (timesN 3) := timesN_measurable' 3
  have h33 : timesN 3 ∘ timesN 3 = timesN 9 := timesN_comp' 3 3
  have hc : timesN 2 ∘ timesN 3 = timesN 3 ∘ timesN 2 := by
    rw [timesN_comp', timesN_comp', mul_comm]
  have h20 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2top : (2 : ENNReal) ≠ ⊤ := by
    first
      | exact ENNReal.two_ne_top
      | norm_num
      | simp
  obtain ⟨ν, hν⟩ : ∃ ν : Measure UnitAddCircle,
      ν = (2⁻¹ : ENNReal) • (μ + μ.map (timesN 3)) := ⟨_, rfl⟩
  have hνapp : ∀ t, MeasurableSet t →
      ν t = 2⁻¹ * (μ t + μ (timesN 3 ⁻¹' t)) := by
    intro t ht
    rw [hν, Measure.smul_apply, Measure.add_apply, Measure.map_apply m3 ht, smul_eq_mul]
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    rw [hνapp _ MeasurableSet.univ, Set.preimage_univ, measure_univ, one_add_one_eq_two,
      ENNReal.inv_mul_cancel h20 h2top]
  have hmap2 : μ.map (timesN 2) = μ := h2.map_eq
  have hmap3_3 : (μ.map (timesN 3)).map (timesN 3) = μ := by
    rw [Measure.map_map m3 m3, h33]
    exact h9.map_eq
  have hmap2_3 : (μ.map (timesN 3)).map (timesN 2) = μ.map (timesN 3) := by
    rw [Measure.map_map m2 m3, hc, ← Measure.map_map m3 m2, hmap2]
  have h2ν : MeasurePreserving (timesN 2) ν ν := by
    refine ⟨m2, ?_⟩
    rw [hν, Measure.map_smul, Measure.map_add _ _ m2, hmap2, hmap2_3]
    all_goals (first | exact m2.aemeasurable | rfl)
  have h3ν : MeasurePreserving (timesN 3) ν ν := by
    refine ⟨m3, ?_⟩
    rw [hν, Measure.map_smul, Measure.map_add _ _ m3, hmap3_3]
    all_goals (first | exact m3.aemeasurable | rw [add_comm])
  have hergν : JointlyErgodic23 ν := by
    intro s hs hs2 hs3
    have hs9 : timesN 9 ⁻¹' s = s := by
      rw [← h33, Set.preimage_comp, hs3, hs3]
    rcases herg s hs hs2 hs9 with h | h
    · left
      rw [hνapp s hs, hs3, h, add_zero, mul_zero]
    · right
      have hc3 : timesN 3 ⁻¹' sᶜ = sᶜ := by rw [Set.preimage_compl, hs3]
      rw [hνapp sᶜ hs.compl, hc3, h, add_zero, mul_zero]
  have hle : ∀ t, MeasurableSet t → μ t ≤ 2 * ν t := by
    intro t ht
    rw [hνapp t ht, ← mul_assoc, ENNReal.mul_inv_cancel h20 h2top, one_mul]
    exact le_self_add
  rcases H ν hνprob h2ν h3ν hergν with hvol | ⟨F, hF⟩
  · left
    intro s hs
    have := hle s hs
    rwa [hvol] at this
  · right
    refine ⟨F, ?_⟩
    have hmeas : MeasurableSet ((F : Set UnitAddCircle)ᶜ) := by
      first
        | exact F.finite_toSet.measurableSet.compl
        | exact (Finset.measurableSet F).compl
        | measurability
    have := hle _ hmeas
    rw [hF, mul_zero] at this
    first
      | exact nonpos_iff_eq_zero.mp this
      | exact le_antisymm this bot_le
      | exact le_antisymm this (zero_le')
