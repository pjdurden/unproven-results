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

/-- `μ` is ergodic for the joint ×4, ×9 action. -/
def JointlyErgodic49 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 4 ⁻¹' s = s → timesN 9 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Every ergodic ×4 ×9-invariant Borel probability measure on the circle is absolutely
continuous with respect to Lebesgue measure, or is carried by a finite set. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 4) μ μ →
    MeasurePreserving (timesN 9) μ μ →
    JointlyErgodic49 μ →
    (μ ≪ volume ∨ ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Proof
open MeasureTheory
open scoped ENNReal

theorem timesN_meas (n : ℕ) : Measurable (timesN n) := by
  unfold timesN
  first
    | exact (continuous_id.nsmul n).measurable
    | exact (continuous_const_smul n).measurable
    | fun_prop
    | measurability

theorem pre_comp (a b c : ℕ) (h : b * a = c) (s : Set UnitAddCircle) :
    timesN a ⁻¹' (timesN b ⁻¹' s) = timesN c ⁻¹' s := by
  subst h
  ext x
  have key : b • (a • x) = (b * a) • x := by
    first
      | exact (smul_smul b a x)
      | exact (mul_smul b a x).symm
      | rw [mul_comm]; exact (mul_nsmul x a b).symm
      | rw [mul_nsmul]
      | simp [mul_nsmul, mul_comm]
  simp only [Set.mem_preimage, timesN, key]

theorem pres {n : ℕ} {μ : Measure UnitAddCircle} (h : MeasurePreserving (timesN n) μ μ)
    {t : Set UnitAddCircle} (ht : MeasurableSet t) : μ (timesN n ⁻¹' t) = μ t := by
  rw [← Measure.map_apply (timesN_meas n) ht, h.map_eq]

def avg (μ : Measure UnitAddCircle) : Measure UnitAddCircle :=
  (4 : ℝ≥0∞)⁻¹ • (μ + μ.map (timesN 2) + μ.map (timesN 3) + μ.map (timesN 6))

theorem avg_apply (μ : Measure UnitAddCircle) {s : Set UnitAddCircle} (hs : MeasurableSet s) :
    avg μ s = (4 : ℝ≥0∞)⁻¹ * (μ s + μ (timesN 2 ⁻¹' s) + μ (timesN 3 ⁻¹' s)
      + μ (timesN 6 ⁻¹' s)) := by
  rw [avg, Measure.smul_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
    Measure.map_apply (timesN_meas 2) hs, Measure.map_apply (timesN_meas 3) hs,
    Measure.map_apply (timesN_meas 6) hs, smul_eq_mul]

theorem avg_prob (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (avg μ) := by
  constructor
  rw [avg_apply μ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem avg_mp2 (μ : Measure UnitAddCircle) (h4 : MeasurePreserving (timesN 4) μ μ) :
    MeasurePreserving (timesN 2) (avg μ) (avg μ) := by
  refine ⟨timesN_meas 2, ?_⟩
  ext s hs
  rw [Measure.map_apply (timesN_meas 2) hs, avg_apply μ (timesN_meas 2 hs), avg_apply μ hs,
    pre_comp 2 2 4 (by norm_num), pre_comp 3 2 6 (by norm_num),
    pre_comp 6 2 12 (by norm_num), ← pre_comp 4 3 12 (by norm_num),
    pres h4 hs, pres h4 (timesN_meas 3 hs)]
  ring

theorem avg_mp3 (μ : Measure UnitAddCircle) (h9 : MeasurePreserving (timesN 9) μ μ) :
    MeasurePreserving (timesN 3) (avg μ) (avg μ) := by
  refine ⟨timesN_meas 3, ?_⟩
  ext s hs
  rw [Measure.map_apply (timesN_meas 3) hs, avg_apply μ (timesN_meas 3 hs), avg_apply μ hs,
    pre_comp 2 3 6 (by norm_num), pre_comp 3 3 9 (by norm_num),
    pre_comp 6 3 18 (by norm_num), ← pre_comp 9 2 18 (by norm_num),
    pres h9 hs, pres h9 (timesN_meas 2 hs)]
  ring

theorem avg_inv_set (μ : Measure UnitAddCircle) {t : Set UnitAddCircle} (ht : MeasurableSet t)
    (h2 : timesN 2 ⁻¹' t = t) (h3 : timesN 3 ⁻¹' t = t) (h0 : μ t = 0) : avg μ t = 0 := by
  rw [avg_apply μ ht, ← pre_comp 3 2 6 (by norm_num), h2, h3, h0]
  simp

theorem avg_erg (μ : Measure UnitAddCircle) (hE : JointlyErgodic49 μ) :
    JointlyErgodic23 (avg μ) := by
  intro s hs h2 h3
  have h4 : timesN 4 ⁻¹' s = s := by rw [← pre_comp 2 2 4 (by norm_num), h2, h2]
  have h9 : timesN 9 ⁻¹' s = s := by rw [← pre_comp 3 3 9 (by norm_num), h3, h3]
  have h2c : timesN 2 ⁻¹' sᶜ = sᶜ := by rw [Set.preimage_compl, h2]
  have h3c : timesN 3 ⁻¹' sᶜ = sᶜ := by rw [Set.preimage_compl, h3]
  rcases hE s hs h4 h9 with h | h
  · exact Or.inl (avg_inv_set μ hs h2 h3 h)
  · exact Or.inr (avg_inv_set μ hs.compl h2c h3c h)

theorem le_four_avg (μ : Measure UnitAddCircle) {t : Set UnitAddCircle} (ht : MeasurableSet t) :
    μ t ≤ 4 * avg μ t := by
  rw [avg_apply μ ht, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by first | simp | norm_num), one_mul]
  first
    | exact le_add_right (le_add_right le_self_add)
    | exact le_trans (le_trans le_self_add le_self_add) le_self_add
    | simp [add_assoc]

theorem main : Hypothesis → Result := by
  intro H μ hμ h4 h9 hE
  haveI := hμ
  rcases H (avg μ) (avg_prob μ) (avg_mp2 μ h4) (avg_mp3 μ h9) (avg_erg μ hE) with hv | ⟨F, hF⟩
  · left
    refine Measure.AbsolutelyContinuous.mk fun t ht h0 => ?_
    have h := le_four_avg μ ht
    rw [hv, h0, mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  · right
    refine ⟨F, ?_⟩
    have h := le_four_avg μ (F.finite_toSet.measurableSet.compl)
    rw [hF, mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
