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

/-- `μ` is ergodic for the joint ×4, ×3 action: every measurable set invariant under
both maps is null or conull. -/
def JointlyErgodic43 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 4 ⁻¹' s = s → timesN 3 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Every jointly ergodic ×4,×3-invariant probability measure on the circle is either
bounded by twice Lebesgue measure (so absolutely continuous with density at most 2),
or carried by a finite set. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 4) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic43 μ →
    ((∀ s : Set UnitAddCircle, μ s ≤ 2 * volume s) ∨
      ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Proof
open MeasureTheory

lemma timesN_measurable (n : ℕ) : Measurable (timesN n) := by
  exact (continuous_nsmul n).measurable

lemma timesN_comp (a b : ℕ) : timesN a ∘ timesN b = timesN (a * b) := by
  funext x
  show a • b • x = (a * b) • x
  exact (smul_smul a b x)

theorem main : Hypothesis → Result := by
  intro H μ hμ h4 h3 herg
  have hm2 := timesN_measurable 2
  have hm3 := timesN_measurable 3
  have hmap4 : μ.map (timesN 4) = μ := h4.map_eq
  have hmap3 : μ.map (timesN 3) = μ := h3.map_eq
  have e4 : timesN 4 = timesN 2 ∘ timesN 2 := by
    rw [timesN_comp]
    all_goals norm_num
  have c23 : timesN 3 ∘ timesN 2 = timesN 2 ∘ timesN 3 := by
    rw [timesN_comp, timesN_comp, Nat.mul_comm]
  have k1 : (μ.map (timesN 2)).map (timesN 2) = μ := by
    rw [Measure.map_map hm2 hm2, ← e4]
    exact hmap4
  have k2 : (μ.map (timesN 2)).map (timesN 3) = μ.map (timesN 2) := by
    rw [Measure.map_map hm3 hm2, c23, ← Measure.map_map hm2 hm3, hmap3]
  obtain ⟨ν, hν⟩ : ∃ ν : Measure UnitAddCircle,
      ν = (2⁻¹ : ENNReal) • (μ + μ.map (timesN 2)) := ⟨_, rfl⟩
  have hν2 : ν.map (timesN 2) = ν := by
    rw [hν, Measure.map_smul, Measure.map_add _ _ hm2, k1, add_comm]
    all_goals exact hm2.aemeasurable
  have hν3 : ν.map (timesN 3) = ν := by
    rw [hν, Measure.map_smul, Measure.map_add _ _ hm3, hmap3, k2]
    all_goals exact hm3.aemeasurable
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, Measure.smul_apply, Measure.add_apply, Measure.map_apply hm2 MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have key : ∀ t : Set UnitAddCircle, MeasurableSet t → timesN 2 ⁻¹' t = t →
      ν t = 2⁻¹ * (μ t + μ t) := by
    intro t ht ht2
    rw [hν, Measure.smul_apply, Measure.add_apply, Measure.map_apply hm2 ht, ht2, smul_eq_mul]
  have hνerg : JointlyErgodic23 ν := by
    intro s hs hs2 hs3
    have hs4 : timesN 4 ⁻¹' s = s := by
      rw [e4, Set.preimage_comp, hs2, hs2]
    have hsc2 : timesN 2 ⁻¹' sᶜ = sᶜ := by
      rw [Set.preimage_compl, hs2]
    rcases herg s hs hs4 hs3 with h | h
    · left
      rw [key s hs hs2, h]
      simp
    · right
      rw [key sᶜ hs.compl hsc2, h]
      simp
  rcases H ν hνprob ⟨hm2, hν2⟩ ⟨hm3, hν3⟩ hνerg with hvol | ⟨F, hF⟩
  · left
    intro s
    have hle : μ s ≤ (μ + μ.map (timesN 2)) s := by
      rw [Measure.add_apply]
      exact le_self_add
    calc μ s ≤ (μ + μ.map (timesN 2)) s := hle
      _ = 2 * ν s := by
        rw [hν, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ = 2 * volume s := by rw [hvol]
  · right
    refine ⟨F, ?_⟩
    rw [hν, Measure.smul_apply, Measure.add_apply, smul_eq_mul] at hF
    have h' : μ ((F : Set UnitAddCircle)ᶜ) + μ.map (timesN 2) ((F : Set UnitAddCircle)ᶜ) = 0 := by
      rcases mul_eq_zero.mp hF with h | h
      · exact absurd h (by simp)
      · exact h
    exact (add_eq_zero.mp h').1
