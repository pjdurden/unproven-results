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
/-- `E` contains no affine copy `x + t A` with `t ≠ 0`. -/
def AvoidsAffineCopies (A E : Set ℝ) : Prop :=
  ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

/-- Every infinite set of reals is avoided by measurable subsets of `[0,1]`
of measure arbitrarily close to `1`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ ε : ℝ, 0 < ε →
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Set.Icc 0 1 ∧
      ENNReal.ofReal (1 - ε) < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F ∧
      AvoidsAffineCopies A F

-- @@ Proof
open MeasureTheory Filter Topology

theorem density_point (E : Set ℝ) (hpos : 0 < (volume : Measure ℝ) E) :
    ∃ x : ℝ, Tendsto (fun r => volume (E ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
  have hdens : ∀ᵐ x ∂(volume : Measure ℝ).restrict E,
      Tendsto (fun r => volume (E ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 1) := by
    first
    | exact Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) E
    | exact Besicovitch.ae_tendsto_measure_inter_div E
    | (filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
          (volume : Measure ℝ) E 1] with x hx
       exact hx (fun _ => x) id tendsto_id
        (by
          filter_upwards [self_mem_nhdsWithin] with r hr
          simp only [Metric.mem_closedBall, dist_self, one_mul, id]
          exact le_of_lt hr))
  have hne : (volume : Measure ℝ).restrict E ≠ 0 := by
    intro h
    rw [Measure.restrict_eq_zero] at h
    exact hpos.ne' h
  haveI : (ae ((volume : Measure ℝ).restrict E)).NeBot := ae_neBot.2 hne
  exact hdens.exists

theorem main : Hypothesis → Result := by
  intro hH A hA ε hε
  obtain ⟨E, hEnm, hEpos, hEav⟩ := hH A hA
  obtain ⟨E0, hE0sub, hE0m, hE0ae⟩ := hEnm.exists_measurable_subset_ae_eq
  have hE0pos : 0 < (volume : Measure ℝ) E0 := by
    rw [measure_congr hE0ae]; exact hEpos
  obtain ⟨x, hx⟩ := density_point E0 hE0pos
  have hlt : ENNReal.ofReal (1 - ε) < 1 := by
    first
    | (rw [ENNReal.ofReal_lt_one]; linarith)
    | (have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
       rw [h1, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
       linarith)
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (1 - ε) <
      volume (E0 ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) := by
    first
    | exact hx.eventually (lt_mem_nhds hlt)
    | exact hx (Ioi_mem_nhds hlt)
  have hpr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr1, hr0⟩ := (hev.and hpr).exists
  have h2r : (0:ℝ) < 2 * r := by linarith
  refine ⟨(fun y : ℝ => (x - r) + 2 * r * y) ⁻¹' (E0 ∩ Metric.closedBall x r), ?_, ?_, ?_, ?_⟩
  · have hmeas : Measurable (fun y : ℝ => (x - r) + 2 * r * y) := by
      first
      | fun_prop
      | exact (continuous_const.add (continuous_const.mul continuous_id)).measurable
      | measurability
    first
    | exact (hE0m.inter measurableSet_closedBall).preimage hmeas
    | exact hmeas (hE0m.inter measurableSet_closedBall)
  · intro y hy
    have hy' : (x - r) + 2 * r * y ∈ E0 ∩ Metric.closedBall x r := hy
    have hb := hy'.2
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hb
    obtain ⟨h1, h2⟩ := hb
    rw [Set.mem_Icc]
    constructor <;> nlinarith
  · have e : ((fun y : ℝ => (x - r) + 2 * r * y) ⁻¹' (E0 ∩ Metric.closedBall x r)) =
        (fun y : ℝ => (2 * r) * y) ⁻¹'
          ((fun z : ℝ => (x - r) + z) ⁻¹' (E0 ∩ Metric.closedBall x r)) := by
      first
      | rfl
      | (ext y; simp)
    have hF : volume ((fun y : ℝ => (x - r) + 2 * r * y) ⁻¹' (E0 ∩ Metric.closedBall x r)) =
        volume (E0 ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) := by
      first
      | (rw [e, Real.volume_preimage_mul_left h2r.ne', measure_preimage_add,
          Real.volume_closedBall, abs_of_pos (inv_pos.mpr h2r),
          ENNReal.ofReal_inv_of_pos h2r, div_eq_mul_inv]
         exact mul_comm _ _)
      | (have e2 : (fun y : ℝ => (2 * r) * y) = fun y : ℝ => (2 * r) • y := rfl
         rw [e, e2, Measure.addHaar_preimage_smul volume h2r.ne', measure_preimage_add,
           Real.volume_closedBall, Module.finrank_self, pow_one,
           abs_of_pos (inv_pos.mpr h2r), ENNReal.ofReal_inv_of_pos h2r, div_eq_mul_inv]
         exact mul_comm _ _)
    rw [hF]
    exact hr1
  · unfold AvoidsAffineCopies
    intro x' t ht hsub
    refine hEav ((x - r) + 2 * r * x') (2 * r * t) (mul_ne_zero h2r.ne' ht) ?_
    intro z hz
    simp only [affineCopy, Set.mem_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    have h1 : x' + t * a ∈
        (fun y : ℝ => (x - r) + 2 * r * y) ⁻¹' (E0 ∩ Metric.closedBall x r) :=
      hsub (Set.mem_image_of_mem (fun a : ℝ => x' + t * a) ha)
    have h2 : (x - r) + 2 * r * (x' + t * a) ∈ E0 ∩ Metric.closedBall x r := h1
    have h3 : (x - r) + 2 * r * x' + 2 * r * t * a = (x - r) + 2 * r * (x' + t * a) := by
      ring
    rw [h3]
    exact hE0sub h2.1

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨F, hFm, -, hFvol, hFav⟩ := hR A hA (1 / 2) (by norm_num)
  refine ⟨F, hFm.nullMeasurableSet, ?_, hFav⟩
  first
  | exact (zero_le _).trans_lt hFvol
  | exact lt_of_le_of_lt bot_le hFvol
