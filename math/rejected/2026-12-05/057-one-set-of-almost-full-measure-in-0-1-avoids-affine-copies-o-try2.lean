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
/-- For every sequence of infinite sets of reals and every `ε > 0` there is a measurable
`E ⊆ [0,1]` missing less than `ε` of `[0,1]` that contains no affine copy `x + t A_k`
(`t ≠ 0`) of any of the sets. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ k, (A k).Infinite) → ∀ ε : ℝ, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc 0 1 ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0:ℝ) 1 \ E) < ENNReal.ofReal ε ∧
      ∀ k : ℕ, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t (A k) ⊆ E)

-- @@ Proof
open MeasureTheory Filter Topology

lemma exists_measurable_avoid (hH : Hypothesis) (A : Set ℝ) (hA : A.Infinite) :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E) := by
  obtain ⟨E, hE, hpos, havoid⟩ := hH A hA
  obtain ⟨F, hFE, hFm, hFae⟩ := hE.exists_measurable_subset_ae_eq
  refine ⟨F, hFm, ?_, ?_⟩
  · rw [measure_congr hFae]; exact hpos
  · intro x t ht hsub
    exact havoid x t ht (hsub.trans hFE)

lemma exists_ball_almost_full {E : Set ℝ} (hE : MeasurableSet E) (hpos : 0 < volume E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x r : ℝ, 0 < r ∧ volume (Eᶜ ∩ Metric.closedBall x r)
      ≤ ENNReal.ofReal δ * ENNReal.ofReal (2 * r) := by
  have h := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure ℝ) hE.compl
  have hex : ∃ x ∈ E, Tendsto (fun r => volume (Eᶜ ∩ Metric.closedBall x r)
      / volume (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    by_contra hcon
    push_neg at hcon
    have h0 : volume E = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp h)
      intro x hx
      rw [Set.mem_setOf_eq]
      intro hT
      have hind : Eᶜ.indicator (1 : ℝ → ENNReal) x = 0 := by
        simp [Set.indicator_apply, hx]
      rw [hind] at hT
      exact hcon x hx hT
    exact hpos.ne' h0
  obtain ⟨x, -, hx⟩ := hex
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Eᶜ ∩ Metric.closedBall x r)
      / volume (Metric.closedBall x r) < ENNReal.ofReal δ :=
    hx.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hδ))
  obtain ⟨r, hr1, hr2⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr2
  refine ⟨x, r, hr, ?_⟩
  rw [Real.volume_closedBall] at hr1
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
    (Or.inl ENNReal.ofReal_ne_top)] at hr1
  exact hr1.le

lemma exists_unit_almost_full (hH : Hypothesis) (A : Set ℝ) (hA : A.Infinite)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Set.Icc 0 1 ∧
      volume (Set.Icc (0:ℝ) 1 \ F) ≤ ENNReal.ofReal δ ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ F) := by
  obtain ⟨E, hE, hpos, havoid⟩ := exists_measurable_avoid hH A hA
  obtain ⟨x, r, hr, hball⟩ := exists_ball_almost_full hE hpos hδ
  have hgm : Measurable (fun z : ℝ => x - r + 2 * r * z) := by fun_prop
  refine ⟨Set.Icc 0 1 ∩ (fun z : ℝ => x - r + 2 * r * z) ⁻¹' E,
    measurableSet_Icc.inter (hE.preimage hgm), Set.inter_subset_left, ?_, ?_⟩
  · have hsub : Set.Icc (0:ℝ) 1 \ (Set.Icc 0 1 ∩ (fun z : ℝ => x - r + 2 * r * z) ⁻¹' E) ⊆
        (fun z : ℝ => 2 * r * z) ⁻¹'
          ((fun y : ℝ => (x - r) + y) ⁻¹' (Eᶜ ∩ Metric.closedBall x r)) := by
      rintro z ⟨⟨hz0, hz1⟩, hzn⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
        Metric.mem_closedBall, Real.dist_eq]
      refine ⟨fun hzE => hzn ⟨⟨hz0, hz1⟩, hzE⟩, ?_⟩
      rw [abs_le]
      constructor <;> nlinarith
    calc volume (Set.Icc (0:ℝ) 1 \ (Set.Icc 0 1 ∩ (fun z : ℝ => x - r + 2 * r * z) ⁻¹' E))
        ≤ volume ((fun z : ℝ => 2 * r * z) ⁻¹'
            ((fun y : ℝ => (x - r) + y) ⁻¹' (Eᶜ ∩ Metric.closedBall x r))) :=
          measure_mono hsub
      _ = ENNReal.ofReal |(2 * r)⁻¹| * volume (Eᶜ ∩ Metric.closedBall x r) := by
          rw [Real.volume_preimage_mul_left (a := 2 * r) (by positivity), measure_preimage_add]
      _ ≤ ENNReal.ofReal |(2 * r)⁻¹| * (ENNReal.ofReal δ * ENNReal.ofReal (2 * r)) := by
          gcongr
      _ = ENNReal.ofReal δ := by
          rw [abs_of_pos (by positivity : (0:ℝ) < (2 * r)⁻¹), mul_comm (ENNReal.ofReal δ),
            ← mul_assoc, ← ENNReal.ofReal_mul (p := (2 * r)⁻¹) (by positivity),
            inv_mul_cancel₀ (show (2 * r : ℝ) ≠ 0 by positivity), ENNReal.ofReal_one, one_mul]
  · intro y t ht hsub
    apply havoid (x - r + 2 * r * y) (2 * r * t) (mul_ne_zero (by positivity) ht)
    intro z hz
    rw [affineCopy, Set.mem_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    have h2 : x - r + 2 * r * (y + t * a) ∈ E :=
      (hsub (Set.mem_image_of_mem (fun a : ℝ => y + t * a) ha)).2
    have h3 : x - r + 2 * r * y + 2 * r * t * a = x - r + 2 * r * (y + t * a) := by ring
    show x - r + 2 * r * y + 2 * r * t * a ∈ E
    rw [h3]
    exact h2

theorem main : Hypothesis → Result := by
  intro hH A hA ε hε
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.mpr hε).ne' ℕ
  have hF : ∀ k, ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Set.Icc 0 1 ∧
      volume (Set.Icc (0:ℝ) 1 \ F) ≤ ENNReal.ofReal (δ k : ℝ) ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t (A k) ⊆ F) :=
    fun k => exists_unit_almost_full hH (A k) (hA k) (NNReal.coe_pos.mpr (hδpos k))
  choose F hFm hFsub hFvol hFavoid using hF
  refine ⟨⋂ k, F k, MeasurableSet.iInter hFm,
    (Set.iInter_subset F 0).trans (hFsub 0), ?_, ?_⟩
  · rw [Set.diff_iInter]
    calc volume (⋃ k, Set.Icc (0:ℝ) 1 \ F k)
        ≤ ∑' k, volume (Set.Icc (0:ℝ) 1 \ F k) := measure_iUnion_le _
      _ ≤ ∑' k, (δ k : ENNReal) := ENNReal.tsum_le_tsum (fun k => by
          have := hFvol k
          rwa [ENNReal.ofReal_coe_nnreal] at this)
      _ < ENNReal.ofReal ε := hδsum
  · intro k x t ht hsub
    exact hFavoid k x t ht (hsub.trans (Set.iInter_subset F k))

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨E, hEm, -, hvol, havoid⟩ := hR (fun _ => A) (fun _ => hA) 1 one_pos
  refine ⟨E, hEm.nullMeasurableSet, ?_, fun x t ht => havoid 0 x t ht⟩
  rw [pos_iff_ne_zero]
  intro h0
  have h1 : volume (Set.Icc (0:ℝ) 1) - volume E ≤ volume (Set.Icc (0:ℝ) 1 \ E) :=
    le_measure_diff
  rw [h0, tsub_zero, Real.volume_Icc] at h1
  have := h1.trans_lt hvol
  simp at this
