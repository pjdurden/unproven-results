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
/-- Simultaneous near-full avoidance: for any sequence of infinite sets of reals and any
`ε > 0`, some measurable `E ⊆ [0,1]` misses less than `ε` of `[0,1]` and contains no affine
copy `x + t A n` with `t ≠ 0`, for every `n`. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n, (A n).Infinite) → ∀ ε : ℝ, 0 < ε →
    ∃ E ⊆ Set.Icc (0:ℝ) 1, MeasurableSet E ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0:ℝ) 1 \ E) < ENNReal.ofReal ε ∧
      ∀ n, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t (A n) ⊆ E)

-- @@ Proof
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

theorem dense_avoid (hH : Hypothesis) (A : Set ℝ) (hA : A.Infinite) (δ : ℝ≥0∞) (hδ : δ ≠ 0) :
    ∃ F ⊆ Icc (0:ℝ) 1, MeasurableSet F ∧ volume (Icc (0:ℝ) 1 \ F) ≤ δ ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ affineCopy x t A ⊆ F := by
  obtain ⟨E0, hE0m, hE0pos, hE0av⟩ := hH A hA
  obtain ⟨E, hEsub, hEm, hEae⟩ := hE0m.exists_measurable_subset_ae_eq
  have hpos : 0 < volume E := by rw [measure_congr hEae]; exact hE0pos
  have hEav : ∀ x t : ℝ, t ≠ 0 → ¬ affineCopy x t A ⊆ E :=
    fun x t ht h => hE0av x t ht (h.trans hEsub)
  have hae := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure ℝ) hEm.compl
  haveI : (ae (volume.restrict E)).NeBot :=
    ae_neBot.2 (by rw [Ne, Measure.restrict_eq_zero]; exact hpos.ne')
  obtain ⟨x, hxE, hx⟩ :=
    ((ae_restrict_mem (μ := volume) hEm).and (ae_restrict_of_ae (s := E) hae)).exists
  have h0 : Eᶜ.indicator 1 x = (0 : ℝ≥0∞) := by simp [Set.indicator_apply, hxE]
  rw [h0] at hx
  have hδpos : (0 : ℝ≥0∞) < δ := pos_iff_ne_zero.2 hδ
  have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ),
      volume (Eᶜ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) < δ :=
    hx (Iio_mem_nhds hδpos)
  have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr1, hr⟩ := (h1.and h2).exists
  have h2r : (0:ℝ) < 2 * r := by linarith
  rw [Real.volume_closedBall] at hr1
  have hne0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.2 h2r).ne'
  have hlt : volume (Eᶜ ∩ Metric.closedBall x r) < δ * ENNReal.ofReal (2 * r) :=
    (ENNReal.div_lt_iff
      (by first | exact Or.inl hne0 | exact Or.inr hne0)
      (by first | exact Or.inl ENNReal.ofReal_ne_top | exact Or.inr ENNReal.ofReal_ne_top)).1 hr1
  refine ⟨Icc 0 1 ∩ (fun u : ℝ => (x - r) + 2 * r * u) ⁻¹' E, inter_subset_left,
    measurableSet_Icc.inter (hEm.preimage (by fun_prop)), ?_, ?_⟩
  · have hsub : Icc (0:ℝ) 1 \ (Icc 0 1 ∩ (fun u : ℝ => (x - r) + 2 * r * u) ⁻¹' E) ⊆
        (fun u : ℝ => (x - r) + 2 * r * u) ⁻¹' (Eᶜ ∩ Metric.closedBall x r) := by
      rintro u ⟨hu, hnot⟩
      show (x - r) + 2 * r * u ∈ Eᶜ ∩ Metric.closedBall x r
      refine ⟨Set.mem_compl (fun h => hnot ⟨hu, h⟩), ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> nlinarith [mul_nonneg hr.le hu.1, mul_nonneg hr.le (sub_nonneg.2 hu.2)]
    have hvol : volume ((fun u : ℝ => (x - r) + 2 * r * u) ⁻¹' (Eᶜ ∩ Metric.closedBall x r))
        = ENNReal.ofReal |(2 * r)⁻¹| * volume (Eᶜ ∩ Metric.closedBall x r) := by
      have e : (fun u : ℝ => (x - r) + 2 * r * u) ⁻¹' (Eᶜ ∩ Metric.closedBall x r)
          = (fun u : ℝ => (2 * r) * u) ⁻¹'
              ((fun v : ℝ => (x - r) + v) ⁻¹' (Eᶜ ∩ Metric.closedBall x r)) := rfl
      rw [e, Real.volume_preimage_mul_left h2r.ne', measure_preimage_add]
    calc volume (Icc (0:ℝ) 1 \ (Icc 0 1 ∩ (fun u : ℝ => (x - r) + 2 * r * u) ⁻¹' E))
        ≤ volume ((fun u : ℝ => (x - r) + 2 * r * u) ⁻¹' (Eᶜ ∩ Metric.closedBall x r)) :=
          measure_mono hsub
      _ = ENNReal.ofReal |(2 * r)⁻¹| * volume (Eᶜ ∩ Metric.closedBall x r) := hvol
      _ ≤ ENNReal.ofReal |(2 * r)⁻¹| * (δ * ENNReal.ofReal (2 * r)) :=
          mul_le_mul' le_rfl hlt.le
      _ = δ := by
          rw [abs_of_pos (inv_pos.2 h2r), mul_left_comm,
            ← ENNReal.ofReal_mul (inv_pos.2 h2r).le, inv_mul_cancel₀ h2r.ne',
            ENNReal.ofReal_one, mul_one]
  · intro x' t ht hsub
    unfold affineCopy at hsub
    apply hEav ((x - r) + 2 * r * x') (2 * r * t) (mul_ne_zero h2r.ne' ht)
    unfold affineCopy
    rintro y ⟨a, ha, rfl⟩
    have hm := hsub (Set.mem_image_of_mem (fun b : ℝ => x' + t * b) ha)
    have h3 : (x - r) + 2 * r * (x' + t * a) ∈ E := hm.2
    have e : (x - r) + 2 * r * x' + 2 * r * t * a = (x - r) + 2 * r * (x' + t * a) := by ring
    show (x - r) + 2 * r * x' + 2 * r * t * a ∈ E
    rw [e]; exact h3

theorem main : Hypothesis → Result := by
  intro hH A hA ε hε
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.2 hε).ne' ℕ
  choose F hFsub hFm hFvol hFav using
    fun n => dense_avoid hH (A n) (hA n) (δ n) (ENNReal.coe_ne_zero.2 (hδpos n).ne')
  refine ⟨⋂ n, F n, (iInter_subset _ 0).trans (hFsub 0), MeasurableSet.iInter hFm, ?_, ?_⟩
  · calc volume (Icc (0:ℝ) 1 \ ⋂ n, F n) = volume (⋃ n, Icc (0:ℝ) 1 \ F n) := by
          rw [diff_iInter]
      _ ≤ ∑' n, volume (Icc (0:ℝ) 1 \ F n) := measure_iUnion_le _
      _ ≤ ∑' n, (δ n : ℝ≥0∞) := ENNReal.tsum_le_tsum hFvol
      _ < ENNReal.ofReal ε := hδsum
  · intro n x t ht hsub
    exact hFav n x t ht (hsub.trans (iInter_subset _ n))
