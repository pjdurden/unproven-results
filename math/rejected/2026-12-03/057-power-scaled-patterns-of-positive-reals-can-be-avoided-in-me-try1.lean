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
/-- The power-scaled copy `{c * a ^ t : a ∈ A}` of a set `A`. -/
def powerCopy (c t : ℝ) (A : Set ℝ) : Set ℝ := (fun a : ℝ => c * a ^ t) '' A

/-- Every infinite set of positive reals is avoided, in the power-scaled sense, by some
measurable set of positive reals of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Ioi 0 → A.Infinite →
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Set.Ioi 0 ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F ∧
      ∀ c t : ℝ, 0 < c → t ≠ 0 → ¬ (powerCopy c t A ⊆ F)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h A hpos hinf
  have hB : (Real.log '' A).Infinite :=
    Set.Infinite.image (Real.log_injOn_pos.mono hpos) hinf
  obtain ⟨E, hEm, hEpos, hE⟩ := h _ hB
  obtain ⟨E', hE'sub, hE'm, hE'ae⟩ := hEm.exists_measurable_subset_ae_eq
  have hE'ne : (MeasureTheory.volume : MeasureTheory.Measure ℝ) E' ≠ 0 := by
    rw [MeasureTheory.measure_congr hE'ae]
    exact hEpos.ne'
  refine ⟨Real.exp '' E', ?_, ?_, ?_, ?_⟩
  · exact hE'm.image_of_continuousOn_injOn Real.continuous_exp.continuousOn
      (fun _ _ _ _ hxy => Real.exp_injective hxy)
  · rintro _ ⟨y, _, rfl⟩
    exact Real.exp_pos y
  · refine pos_iff_ne_zero.mpr fun h0 => hE'ne ?_
    have hdiff : DifferentiableOn ℝ Real.log (Real.exp '' E') := by
      refine Real.differentiableOn_log.mono ?_
      rintro _ ⟨y, _, rfl⟩
      exact (Real.exp_pos y).ne'
    have himg :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) hdiff h0
    refine MeasureTheory.measure_mono_null ?_ himg
    intro y hy
    exact ⟨Real.exp y, ⟨y, hy, rfl⟩, Real.log_exp y⟩
  · intro c t hc ht hsub
    apply hE (Real.log c) t ht
    intro z hz
    obtain ⟨b, ⟨a, ha, rfl⟩, rfl⟩ := hz
    have hapos : (0 : ℝ) < a := hpos ha
    obtain ⟨y, hy, hyeq⟩ := hsub ⟨a, ha, rfl⟩
    have hyeq' : Real.exp y = c * a ^ t := hyeq
    have hy' : y = Real.log c + t * Real.log a := by
      rw [← Real.log_rpow hapos, ← Real.log_mul hc.ne' (Real.rpow_pos_of_pos hapos t).ne',
        ← hyeq', Real.log_exp]
    show Real.log c + t * Real.log a ∈ E
    rw [← hy']
    exact hE'sub hy
