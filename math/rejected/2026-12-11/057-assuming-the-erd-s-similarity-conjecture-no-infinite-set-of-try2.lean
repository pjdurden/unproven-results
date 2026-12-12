-- @@ Hyp
/-- The image of `A` under the affine map `a ↦ x + t * a`. -/
def affineCopy (x t : ℝ) (A : Set ℝ) : Set ℝ := (fun a : ℝ => x + t * a) '' A

/-- Erdos similarity conjecture: for every infinite set `A` of reals there is a Lebesgue
measurable set of positive measure containing no affine copy `x + t A` with `t ≠ 0`. -/
def Hypothesis : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ E : Set ℝ, MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Stmt
/-- The power-similar copy `{c * a ^ t : a ∈ A}` of `A`. -/
def powerCopy (c t : ℝ) (A : Set ℝ) : Set ℝ := (fun a : ℝ => c * a ^ t) '' A

/-- Every infinite set of positive reals is avoided, in all its power-similar copies
`c * A ^ t` with `t ≠ 0`, by a Borel subset of `(0, ∞)` of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Ioi 0 → A.Infinite →
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Set.Ioi 0 ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F ∧
      ∀ c t : ℝ, t ≠ 0 → ¬ (powerCopy c t A ⊆ F)

-- @@ Proof
open MeasureTheory in
theorem main : Hypothesis → Result := by
  intro H A hA hinf
  have hinf' : (Real.log '' A).Infinite :=
    hinf.image (Real.log_injOn_pos.mono hA)
  obtain ⟨E, hEm, hEpos, hEav⟩ := H _ hinf'
  obtain ⟨E', hE'sub, hE'm, hE'ae⟩ := hEm.exists_measurable_subset_ae_eq
  have hE'vol : volume E' = volume E := measure_congr hE'ae
  refine ⟨Real.log ⁻¹' E' ∩ Set.Ioi 0,
    (Real.measurable_log hE'm).inter measurableSet_Ioi, Set.inter_subset_right, ?_, ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    have h1 : volume (Real.log '' (Real.log ⁻¹' E' ∩ Set.Ioi 0)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (Real.differentiableOn_log.mono (fun x hx => (ne_of_gt hx.2 : x ≠ 0))) h0
    have h2 : E' ⊆ Real.log '' (Real.log ⁻¹' E' ∩ Set.Ioi 0) := by
      intro y hy
      refine ⟨Real.exp y, ⟨?_, Real.exp_pos y⟩, Real.log_exp y⟩
      rw [Set.mem_preimage, Real.log_exp]
      exact hy
    have h3 : volume E' = 0 := measure_mono_null h2 h1
    rw [hE'vol] at h3
    exact hEpos.ne' h3
  · intro c t ht hsub
    apply hEav (Real.log c) t ht
    intro y hy
    unfold affineCopy at hy
    obtain ⟨b, ⟨a, ha, rfl⟩, rfl⟩ := hy
    have hmem : c * a ^ t ∈ Real.log ⁻¹' E' ∩ Set.Ioi 0 :=
      hsub (by unfold powerCopy; exact Set.mem_image_of_mem _ ha)
    have hapos : 0 < a := hA ha
    have h4 : 0 < a ^ t := Real.rpow_pos_of_pos hapos t
    have hcpos : 0 < c := by
      have h3 : 0 < c * a ^ t := hmem.2
      by_contra hc
      push_neg at hc
      nlinarith
    have hlog : Real.log (c * a ^ t) = Real.log c + t * Real.log a := by
      rw [Real.log_mul hcpos.ne' h4.ne', Real.log_rpow hapos]
    have h5 : Real.log (c * a ^ t) ∈ E' := hmem.1
    rw [hlog] at h5
    show Real.log c + t * Real.log a ∈ E
    exact hE'sub h5
