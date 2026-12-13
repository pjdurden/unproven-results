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
/-- For every infinite set `A` of positive reals there is a measurable set `E ⊆ (0,∞)` of
positive measure containing no power-similar copy `{x * a ^ t : a ∈ A}` with `x > 0`, `t ≠ 0`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Ioi 0 → A.Infinite →
    ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ x t : ℝ, 0 < x → t ≠ 0 → ∃ a ∈ A, x * a ^ t ∉ E

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro H A hApos hAinf
  have hB : (Real.log '' A).Infinite := hAinf.image (Real.log_injOn_pos.mono hApos)
  obtain ⟨F, hFm, hFpos, hFav⟩ := H _ hB
  obtain ⟨T, hTF, hTm, hTae⟩ := hFm.exists_measurable_subset_ae_eq
  have hTpos : 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) T := by
    rw [MeasureTheory.measure_congr hTae]; exact hFpos
  refine ⟨Set.Ioi 0 ∩ Real.log ⁻¹' T, Set.inter_subset_left,
    measurableSet_Ioi.inter (Real.measurable_log hTm), ?_, ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    have hdiff : DifferentiableOn ℝ Real.log (Set.Ioi 0 ∩ Real.log ⁻¹' T) := fun y hy =>
      (Real.differentiableAt_log (ne_of_gt hy.1)).differentiableWithinAt
    have himg := MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) hdiff h0
    have hsub : T ⊆ Real.log '' (Set.Ioi 0 ∩ Real.log ⁻¹' T) := by
      intro y hy
      refine ⟨Real.exp y, ⟨Real.exp_pos y, ?_⟩, Real.log_exp y⟩
      show Real.log (Real.exp y) ∈ T
      rw [Real.log_exp]
      exact hy
    have := MeasureTheory.measure_mono_null hsub himg
    exact (ne_of_gt hTpos) this
  · intro x t hx ht
    by_contra hcon
    push_neg at hcon
    apply hFav (Real.log x) t ht
    rintro _ ⟨b, ⟨a, haA, rfl⟩, rfl⟩
    have ha : 0 < a := hApos haA
    have hmem : Real.log (x * a ^ t) ∈ T := (hcon a haA).2
    have hlog : Real.log (x * a ^ t) = Real.log x + t * Real.log a := by
      rw [Real.log_mul (ne_of_gt hx) (ne_of_gt (Real.rpow_pos_of_pos ha t)), Real.log_rpow ha]
    show Real.log x + t * Real.log a ∈ F
    rw [← hlog]
    exact hTF hmem
