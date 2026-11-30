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
/-- For every infinite set `A` of reals and every `ε > 0` there is a measurable subset of
`[0,1]` of measure greater than `1 - ε` containing no affine copy `x + t A` with `t ≠ 0`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ ε : ℝ, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (0:ℝ) 1 ∧
      ENNReal.ofReal (1 - ε) < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Proof
open MeasureTheory Filter Topology Set

lemma scale_measure (c a : ℝ) (ha : 0 < a) (S : Set ℝ) :
    (volume : Measure ℝ) ((fun u : ℝ => c + a * u) ⁻¹' S) = ENNReal.ofReal a⁻¹ * volume S := by
  have h1 : (fun u : ℝ => c + a * u) ⁻¹' S
      = (fun u : ℝ => a * u) ⁻¹' ((fun v : ℝ => c + v) ⁻¹' S) := rfl
  rw [h1, Real.volume_preimage_mul_left ha.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr ha)]

theorem main : Hypothesis → Result := by
  intro hH A hA ε hε
  obtain ⟨E0, hE0m, hE0pos, hE0av⟩ := hH A hA
  obtain ⟨E1, hE1sub, hE1m, hE1ae⟩ := hE0m.exists_measurable_subset_ae_eq
  have hE1pos : 0 < (volume : Measure ℝ) E1 := by rwa [measure_congr hE1ae]
  have hE1av : ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E1) :=
    fun x t ht h => hE0av x t ht (h.trans hE1sub)
  have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure ℝ) hE1m
  have hex : ∃ x ∈ E1, Tendsto (fun r => (volume : Measure ℝ) (E1 ∩ Metric.closedBall x r)
      / (volume : Measure ℝ) (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
    by_contra hne
    apply hE1pos.ne'
    apply measure_mono_null _ (ae_iff.1 hdens)
    intro y hy
    simp only [mem_setOf_eq, indicator_of_mem hy, Pi.one_apply]
    exact fun h => hne ⟨y, hy, h⟩
  obtain ⟨x, hxE, hx⟩ := hex
  have hlt : ENNReal.ofReal (1 - ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  have hev := (hx.eventually (Ioi_mem_nhds hlt)).and
    (eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi (0:ℝ))
  obtain ⟨r, hr1, hr0⟩ := hev.exists
  simp only [mem_Ioi] at hr1 hr0
  have ha : 0 < 2 * r := mul_pos two_pos hr0
  refine ⟨Icc 0 1 ∩ (fun u : ℝ => (x - r) + (2 * r) * u) ⁻¹' E1, ?_, inter_subset_left, ?_, ?_⟩
  · exact measurableSet_Icc.inter (hE1m.preimage (by fun_prop))
  · have hpre : Icc 0 1 ∩ (fun u : ℝ => (x - r) + (2 * r) * u) ⁻¹' E1
        = (fun u : ℝ => (x - r) + (2 * r) * u) ⁻¹' (E1 ∩ Metric.closedBall x r) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Real.closedBall_eq_Icc]
      constructor
      · rintro ⟨⟨h0, h1⟩, hu⟩
        exact ⟨hu, by nlinarith, by nlinarith⟩
      · rintro ⟨hu, h0, h1⟩
        refine ⟨⟨?_, ?_⟩, hu⟩ <;> nlinarith
    rw [hpre, scale_measure _ _ ha, ENNReal.ofReal_inv_of_pos ha, ← ENNReal.div_eq_inv_mul]
    rwa [Real.volume_closedBall] at hr1
  · intro y s hs hsub
    apply hE1av ((x - r) + (2 * r) * y) ((2 * r) * s) (mul_ne_zero ha.ne' hs)
    intro z hz
    unfold affineCopy at hz
    obtain ⟨α, hα, rfl⟩ := hz
    have h1 : y + s * α ∈ affineCopy y s A := by
      unfold affineCopy
      exact ⟨α, hα, rfl⟩
    have h2 := (hsub h1).2
    simp only [mem_preimage] at h2
    have heq : (x - r) + (2 * r) * y + (2 * r * s) * α = (x - r) + (2 * r) * (y + s * α) := by
      ring
    show (x - r) + (2 * r) * y + (2 * r * s) * α ∈ E1
    rw [heq]
    exact h2

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨E, hEm, -, hlt, hav⟩ := hR A hA 1 one_pos
  exact ⟨E, hEm.nullMeasurableSet, lt_of_le_of_lt (by simp) hlt, hav⟩
