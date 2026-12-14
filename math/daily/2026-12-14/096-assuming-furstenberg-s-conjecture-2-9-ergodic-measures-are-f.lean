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

/-- `μ` is ergodic for the joint ×2, ×9 action: every measurable set that is
invariant under both maps is null or conull. -/
def JointlyErgodic29 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 2 ⁻¹' s = s → timesN 9 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Every ×2, ×9 invariant, jointly ergodic probability measure on the circle is
bounded by twice Lebesgue measure, or is supported on a finite set. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 9) μ μ →
    JointlyErgodic29 μ →
    ((∀ s : Set UnitAddCircle, MeasurableSet s → μ s ≤ 2 * volume s) ∨
      ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Proof
open MeasureTheory

lemma timesN_timesN (a b : ℕ) (x : UnitAddCircle) :
    timesN b (timesN a x) = timesN (b * a) x := by
  show b • a • x = (b * a) • x
  exact smul_smul b a x

lemma preimage_timesN_timesN (a b : ℕ) (s : Set UnitAddCircle) :
    timesN a ⁻¹' (timesN b ⁻¹' s) = timesN (b * a) ⁻¹' s := by
  ext x
  simp only [Set.mem_preimage, timesN_timesN]

lemma continuous_timesN (n : ℕ) : Continuous (timesN n) := by
  unfold timesN
  exact continuous_nsmul n

lemma measurable_timesN (n : ℕ) : Measurable (timesN n) :=
  (continuous_timesN n).measurable

lemma pres {μ : Measure UnitAddCircle} {n : ℕ} (h : MeasurePreserving (timesN n) μ μ)
    {s : Set UnitAddCircle} (hs : MeasurableSet s) : μ (timesN n ⁻¹' s) = μ s := by
  rw [← Measure.map_apply (measurable_timesN n) hs, h.map_eq]

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro μ hμ h2 h9 herg
  have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
  have h2ne : (2 : ENNReal) ≠ 0 := by norm_num
  have m2 : Measurable (timesN 2) := measurable_timesN 2
  have m3 : Measurable (timesN 3) := measurable_timesN 3
  have e9 : ∀ s : Set UnitAddCircle,
      timesN 3 ⁻¹' (timesN 3 ⁻¹' s) = timesN 9 ⁻¹' s := by
    intro s
    have e : (3:ℕ) * 3 = 9 := by norm_num
    rw [preimage_timesN_timesN, e]
  have e6 : ∀ s : Set UnitAddCircle,
      timesN 3 ⁻¹' (timesN 2 ⁻¹' s) = timesN 2 ⁻¹' (timesN 3 ⁻¹' s) := by
    intro s
    rw [preimage_timesN_timesN 3 2 s, preimage_timesN_timesN 2 3 s, Nat.mul_comm]
  obtain ⟨ν, hν⟩ : ∃ ν : Measure UnitAddCircle,
      ν = (2 : ENNReal)⁻¹ • (μ + Measure.map (timesN 3) μ) := ⟨_, rfl⟩
  have hνs : ∀ s : Set UnitAddCircle, MeasurableSet s →
      ν s = (2 : ENNReal)⁻¹ * (μ s + μ (timesN 3 ⁻¹' s)) := by
    intro s hs
    rw [hν, Measure.smul_apply, Measure.add_apply, Measure.map_apply m3 hs, smul_eq_mul]
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    rw [hνs _ MeasurableSet.univ, Set.preimage_univ, measure_univ, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel h2ne h2top
  have hν2 : MeasurePreserving (timesN 2) ν ν := by
    refine ⟨m2, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply m2 hs, hνs _ (m2 hs), hνs _ hs, e6, pres h2 hs, pres h2 (m3 hs)]
  have hν3 : MeasurePreserving (timesN 3) ν ν := by
    refine ⟨m3, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply m3 hs, hνs _ (m3 hs), hνs _ hs, e9, pres h9 hs, add_comm]
  have hνerg : JointlyErgodic23 ν := by
    intro s hs hs2 hs3
    have hs9 : timesN 9 ⁻¹' s = s := by rw [← e9, hs3, hs3]
    rcases herg s hs hs2 hs9 with h0 | h0
    · left
      rw [hνs _ hs, hs3, h0, add_zero, mul_zero]
    · right
      have hc3 : timesN 3 ⁻¹' sᶜ = sᶜ := by rw [Set.preimage_compl, hs3]
      rw [hνs _ hs.compl, hc3, h0, add_zero, mul_zero]
  rcases H ν hνprob hν2 hν3 hνerg with hvol | ⟨F, hF⟩
  · left
    intro s hs
    rw [← hvol, hνs _ hs, ← mul_assoc,
      ENNReal.mul_inv_cancel h2ne h2top, one_mul]
    exact le_self_add
  · right
    refine ⟨F, ?_⟩
    have hFm : MeasurableSet ((F : Set UnitAddCircle)ᶜ) :=
      F.finite_toSet.measurableSet.compl
    rw [hνs _ hFm] at hF
    have hsum : μ ((F : Set UnitAddCircle)ᶜ)
        + μ (timesN 3 ⁻¹' (F : Set UnitAddCircle)ᶜ) = 0 := by
      rcases mul_eq_zero.mp hF with h | h
      · exact absurd h (ENNReal.inv_ne_zero.mpr h2top)
      · exact h
    exact (add_eq_zero.mp hsum).1
