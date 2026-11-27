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
/-- For any countable family of bounded infinite sets of reals there is one lower semicontinuous
function with finite integral which, on every nontrivial affine copy of every member of the
family, exceeds every bound at infinitely many points. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n, (A n).Infinite ∧ Bornology.IsBounded (A n)) →
    ∃ f : ℝ → ENNReal, LowerSemicontinuous f ∧
      MeasureTheory.lintegral (MeasureTheory.volume : MeasureTheory.Measure ℝ) f < ⊤ ∧
      ∀ (n : ℕ) (x t : ℝ), t ≠ 0 → ∀ C : ℕ,
        {a : ℝ | a ∈ A n ∧ (C : ENNReal) < f (x + t * a)}.Infinite

-- @@ Proof
open MeasureTheory Filter
open scoped Topology ENNReal

lemma local_hit (H : Hypothesis) (B : Set ℝ) (hB : B.Infinite) (s : ℝ) (δ : ℝ≥0∞)
    (hδ : 0 < δ) :
    ∃ U : Set ℝ, (volume : Measure ℝ) U ≤ δ ∧ ∀ x t : ℝ, t ≠ 0 →
      (∀ b ∈ B, x + t * b ∈ Set.Icc s (s + 1)) → ∃ b ∈ B, x + t * b ∈ U := by
  obtain ⟨E0, hE0, hpos0, hav0⟩ := H B hB
  obtain ⟨E, hEsub, hEm, hEeq⟩ := hE0.exists_measurable_subset_ae_eq
  have hpos : 0 < (volume : Measure ℝ) E := by
    rw [measure_congr hEeq]
    exact hpos0
  have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure ℝ) hEm.compl
  have hx : ∃ x ∈ E, Tendsto (fun r : ℝ => (volume : Measure ℝ) (Eᶜ ∩ Metric.closedBall x r) /
      (volume : Measure ℝ) (Metric.closedBall x r)) (𝓝[>] (0 : ℝ))
      (𝓝 (Eᶜ.indicator (1 : ℝ → ℝ≥0∞) x)) := by
    by_contra hne
    have hsub : E ⊆ {x | ¬ Tendsto (fun r : ℝ =>
        (volume : Measure ℝ) (Eᶜ ∩ Metric.closedBall x r) /
        (volume : Measure ℝ) (Metric.closedBall x r)) (𝓝[>] (0 : ℝ))
        (𝓝 (Eᶜ.indicator (1 : ℝ → ℝ≥0∞) x))} := fun x hx hp => hne ⟨x, hx, hp⟩
    have h0 := measure_mono_null hsub (ae_iff.1 hdens)
    exact hpos.ne' h0
  obtain ⟨x0, hx0E, hT⟩ := hx
  have hz : Eᶜ.indicator (1 : ℝ → ℝ≥0∞) x0 = 0 := by
    first
      | simp [hx0E]
      | simp [Set.indicator, hx0E]
  rw [hz] at hT
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrpos⟩ := (((tendsto_order.1 hT).2 δ hδ).and hev).exists
  have hr' : (volume : Measure ℝ) (Eᶜ ∩ Metric.closedBall x0 r) /
      (volume : Measure ℝ) (Metric.closedBall x0 r) < δ := hr
  have h2r : 0 < 2 * r := by linarith
  rw [Real.volume_closedBall] at hr'
  have hb0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.2 h2r).ne'
  have hle : (volume : Measure ℝ) (Eᶜ ∩ Metric.closedBall x0 r) ≤ δ * ENNReal.ofReal (2 * r) :=
    (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl ENNReal.ofReal_ne_top)).1 hr'.le
  refine ⟨(fun y : ℝ => (2 * r) * y) ⁻¹' ((fun y : ℝ => (x0 - r - 2 * r * s) + y) ⁻¹'
    (Eᶜ ∩ Metric.closedBall x0 r)), ?_, ?_⟩
  · rw [Real.volume_preimage_mul_left h2r.ne', measure_preimage_add,
      abs_of_pos (inv_pos.2 h2r)]
    calc ENNReal.ofReal (2 * r)⁻¹ * (volume : Measure ℝ) (Eᶜ ∩ Metric.closedBall x0 r)
        ≤ ENNReal.ofReal (2 * r)⁻¹ * (δ * ENNReal.ofReal (2 * r)) := mul_le_mul' le_rfl hle
      _ = δ * (ENNReal.ofReal (2 * r)⁻¹ * ENNReal.ofReal (2 * r)) := mul_left_comm _ _ _
      _ = δ := by
        rw [← ENNReal.ofReal_mul (inv_pos.2 h2r).le, inv_mul_cancel₀ h2r.ne',
          ENNReal.ofReal_one, mul_one]
  · intro x t ht hsub
    by_contra hno
    apply hav0 (x0 - r - 2 * r * s + 2 * r * x) (2 * r * t) (mul_ne_zero h2r.ne' ht)
    rintro _ ⟨b, hb, rfl⟩
    apply hEsub
    by_contra hnE
    apply hno
    refine ⟨b, hb, ?_⟩
    have heq : (x0 - r - 2 * r * s) + 2 * r * (x + t * b)
        = x0 - r - 2 * r * s + 2 * r * x + 2 * r * t * b := by ring
    show (x0 - r - 2 * r * s) + 2 * r * (x + t * b) ∈ Eᶜ ∩ Metric.closedBall x0 r
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hnE
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      obtain ⟨h1, h2⟩ := hsub b hb
      have a1 := mul_nonneg h2r.le (sub_nonneg.2 h1)
      have a2 := mul_nonneg h2r.le (sub_nonneg.2 h2)
      constructor <;> nlinarith [a1, a2]

/-- The points of `A` other than `p` within distance `1/(m+1)` of `p`. -/
def punct (A : Set ℝ) (p : ℝ) (m : ℕ) : Set ℝ :=
  {a | a ∈ A ∧ a ≠ p ∧ |a - p| < 1 / ((m : ℝ) + 1)}

lemma punct_infinite (A : Set ℝ) (p : ℝ) (hp : ∃ᶠ y in 𝓝 p, y ≠ p ∧ y ∈ A) (m : ℕ) :
    (punct A p m).Infinite := by
  intro hfin
  have hcl : IsClosed (punct A p m) := Set.Finite.isClosed hfin
  have hpn : p ∉ punct A p m := fun h => h.2.1 rfl
  have h1 : ∀ᶠ y in 𝓝 p, y ∉ punct A p m := hcl.isOpen_compl.mem_nhds hpn
  have h2 : ∀ᶠ y in 𝓝 p, |y - p| < 1 / ((m : ℝ) + 1) := by
    filter_upwards [Metric.ball_mem_nhds p
      (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)] with y hy
    rwa [Metric.mem_ball, Real.dist_eq] at hy
  obtain ⟨y, ⟨hyp, hyA⟩, hy1, hy2⟩ := (hp.and_eventually (h1.and h2)).exists
  exact hy1 ⟨hyA, hyp, hy2⟩

lemma global_hit (H : Hypothesis) (A : Set ℝ) (hA : A.Infinite)
    (hAb : Bornology.IsBounded A) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ V : Set ℝ, IsOpen V ∧ (volume : Measure ℝ) V < ε ∧
      ∀ x t : ℝ, t ≠ 0 → {a : ℝ | a ∈ A ∧ x + t * a ∈ V}.Infinite := by
  obtain ⟨R, hR⟩ := hAb.subset_closedBall (0 : ℝ)
  obtain ⟨p, -, hp⟩ :=
    hA.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : ℝ) R) hR
  have hp' : ∃ᶠ y in 𝓝 p, y ≠ p ∧ y ∈ A := accPt_iff_frequently.1 hp
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable' hε (ℕ × ℤ)
  have hex := fun i : ℕ × ℤ => local_hit H (punct A p i.1) (punct_infinite A p hp' i.1)
    ((i.2 : ℝ) / 2) (ε' i) (hε'pos i)
  choose U hUvol hUhit using hex
  have hlt : (volume : Measure ℝ) (⋃ i, U i) < ε :=
    lt_of_le_of_lt ((measure_iUnion_le U).trans (ENNReal.tsum_le_tsum hUvol)) hε'sum
  obtain ⟨V, hUV, hVo, hVlt⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
  refine ⟨V, hVo, hVlt, ?_⟩
  intro x t ht hfin
  have hcl : IsClosed ({a : ℝ | a ∈ A ∧ x + t * a ∈ V} \ {p}) :=
    (Set.Finite.subset hfin Set.diff_subset).isClosed
  have hnb : ({a : ℝ | a ∈ A ∧ x + t * a ∈ V} \ {p})ᶜ ∈ 𝓝 p :=
    hcl.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hnb
  have htp : 0 < |t| := abs_pos.2 ht
  have hmin : 0 < min η (1 / (4 * |t|)) := lt_min hη (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hmin
  have hcopy : ∀ b ∈ punct A p m, x + t * b ∈
      Set.Icc (((⌊2 * (x + t * p) - 1 / 2⌋ : ℤ) : ℝ) / 2)
        (((⌊2 * (x + t * p) - 1 / 2⌋ : ℤ) : ℝ) / 2 + 1) := by
    rintro b ⟨_, _, hb3⟩
    have hk1 := Int.floor_le (2 * (x + t * p) - 1 / 2)
    have hk2 := Int.lt_floor_add_one (2 * (x + t * p) - 1 / 2)
    have h4 : |b - p| < 1 / (4 * |t|) := hb3.trans (hm.trans_le (min_le_right _ _))
    have h5 : |t * (b - p)| ≤ 1 / 4 := by
      rw [abs_mul]
      have h6 : |t| * |b - p| ≤ |t| * (1 / (4 * |t|)) :=
        mul_le_mul_of_nonneg_left h4.le htp.le
      have e : |t| * (1 / (4 * |t|)) = 1 / 4 := by
        have hne : |t| ≠ 0 := htp.ne'
        field_simp
      linarith
    rw [abs_le] at h5
    obtain ⟨h7, h8⟩ := h5
    have e2 : x + t * b = x + t * p + t * (b - p) := by ring
    rw [e2]
    constructor <;> linarith
  obtain ⟨b, ⟨hbA, hbp, hb3⟩, hbU⟩ :=
    hUhit (m, ⌊2 * (x + t * p) - 1 / 2⌋) x t ht hcopy
  have hb3' : |b - p| < 1 / ((m : ℝ) + 1) := hb3
  have hbball : b ∈ Metric.ball p η := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hb3'.trans (hm.trans_le (min_le_left _ _))
  exact hball hbball ⟨⟨hbA, hUV (Set.mem_iUnion.2 ⟨_, hbU⟩)⟩, hbp⟩

theorem main : Hypothesis → Result := by
  intro H A hA
  obtain ⟨ε', hpos, hsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) (ℕ × ℕ)
  have hex := fun i : ℕ × ℕ => global_hit H (A i.1) (hA i.1).1 (hA i.1).2
    (ε' i / ((i.2 : ℝ≥0∞) + 1))
    (ENNReal.div_pos (hpos i).ne'
      (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)).ne'
  choose V hVo hVvol hVhit using hex
  refine ⟨fun y => ∑' i : ℕ × ℕ, (V i).indicator (fun _ => (i.2 : ℝ≥0∞) + 1) y, ?_, ?_, ?_⟩
  · exact lowerSemicontinuous_tsum fun i =>
      (hVo i).lowerSemicontinuous_indicator (by simp)
  · have hm : ∀ i : ℕ × ℕ, AEMeasurable
        (fun y : ℝ => (V i).indicator (fun _ => (i.2 : ℝ≥0∞) + 1) y) (volume : Measure ℝ) :=
      fun i => (measurable_const.indicator (hVo i).measurableSet).aemeasurable
    have hI : lintegral (volume : Measure ℝ)
        (fun y => ∑' i : ℕ × ℕ, (V i).indicator (fun _ => (i.2 : ℝ≥0∞) + 1) y)
        = ∑' i : ℕ × ℕ, ((i.2 : ℝ≥0∞) + 1) * (volume : Measure ℝ) (V i) :=
      (lintegral_tsum hm).trans
        (tsum_congr fun i => lintegral_indicator_const (hVo i).measurableSet _)
    have hS : ∑' i : ℕ × ℕ, ((i.2 : ℝ≥0∞) + 1) * (volume : Measure ℝ) (V i)
        ≤ ∑' i : ℕ × ℕ, ε' i := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      exact (mul_le_mul' le_rfl (hVvol i).le).trans ENNReal.mul_div_le
    rw [hI]
    exact lt_of_le_of_lt hS (hsum.trans ENNReal.one_lt_top)
  · intro n x t ht C hfin
    refine hVhit (n, C) x t ht (Set.Finite.subset hfin ?_)
    rintro a ⟨haA, haV⟩
    refine ⟨haA, ?_⟩
    have h1 : (C : ℝ≥0∞) < (C : ℝ≥0∞) + 1 :=
      ENNReal.lt_add_right (ENNReal.natCast_ne_top C) one_ne_zero
    have h2 : (V (n, C)).indicator (fun _ : ℝ => (C : ℝ≥0∞) + 1) (x + t * a)
        = (C : ℝ≥0∞) + 1 := Set.indicator_of_mem haV _
    have h3 : (V (n, C)).indicator (fun _ : ℝ => (C : ℝ≥0∞) + 1) (x + t * a)
        ≤ ∑' i : ℕ × ℕ, (V i).indicator (fun _ : ℝ => (i.2 : ℝ≥0∞) + 1) (x + t * a) :=
      ENNReal.le_tsum (f := fun i : ℕ × ℕ =>
        (V i).indicator (fun _ : ℝ => (i.2 : ℝ≥0∞) + 1) (x + t * a)) (n, C)
    rw [h2] at h3
    exact lt_of_lt_of_le h1 h3

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  by_cases hb : Bornology.IsBounded A
  · obtain ⟨f, hf, hint, hhit⟩ := hR (fun _ => A) (fun _ => ⟨hA, hb⟩)
    have hm : Measurable f := hf.measurable
    have hEm : ∀ M : ℕ, MeasurableSet {y : ℝ | f y ≤ (M : ℝ≥0∞)} :=
      fun M => measurableSet_le hm measurable_const
    have hex : ∃ M : ℕ, 0 < (volume : Measure ℝ) {y : ℝ | f y ≤ (M : ℝ≥0∞)} := by
      by_contra hne
      have h0 : ∀ M : ℕ, (volume : Measure ℝ) {y : ℝ | f y ≤ (M : ℝ≥0∞)} = 0 := fun M => by
        by_contra h
        exact hne ⟨M, pos_iff_ne_zero.2 h⟩
      have hU : (volume : Measure ℝ) (⋃ M : ℕ, {y : ℝ | f y ≤ (M : ℝ≥0∞)}) = 0 :=
        measure_iUnion_null h0
      have hae : (volume : Measure ℝ) {y : ℝ | ¬ f y < ⊤} = 0 :=
        ae_iff.1 (ae_lt_top hm hint.ne)
      have hcov : (Set.univ : Set ℝ) ⊆
          (⋃ M : ℕ, {y : ℝ | f y ≤ (M : ℝ≥0∞)}) ∪ {y : ℝ | ¬ f y < ⊤} := by
        intro y _
        by_cases hy : f y < ⊤
        · left
          obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hy.ne
          exact Set.mem_iUnion.2 ⟨M, hM.le⟩
        · right
          exact hy
      have hz := measure_mono_null hcov (measure_union_null hU hae)
      simp at hz
    obtain ⟨M, hM⟩ := hex
    refine ⟨{y : ℝ | f y ≤ (M : ℝ≥0∞)}, (hEm M).nullMeasurableSet, hM, ?_⟩
    intro x t ht hsub
    obtain ⟨a, haA, haC⟩ := (hhit 0 x t ht M).nonempty
    have h1 : f (x + t * a) ≤ (M : ℝ≥0∞) := hsub ⟨a, haA, rfl⟩
    exact absurd h1 (not_le.2 haC)
  · refine ⟨Set.Icc (0 : ℝ) 1, measurableSet_Icc.nullMeasurableSet,
      by simp [Real.volume_Icc], ?_⟩
    intro x t ht hsub
    apply hb
    refine isBounded_iff_forall_norm_le.2 ⟨(1 + |x|) / |t|, fun a ha => ?_⟩
    have h : x + t * a ∈ Set.Icc (0 : ℝ) 1 := hsub ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := h
    rw [Real.norm_eq_abs, le_div_iff₀ (abs_pos.2 ht), ← abs_mul, abs_le]
    have h3 := neg_abs_le x
    have h4 := le_abs_self x
    constructor <;> nlinarith [h1, h2, h3, h4]
