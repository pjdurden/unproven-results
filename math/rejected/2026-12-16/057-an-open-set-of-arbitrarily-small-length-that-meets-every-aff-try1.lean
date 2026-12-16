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
/-- For every sequence of bounded infinite sets of reals and every `ε > 0` there is an open set of
length less than `ε` meeting every nondegenerate affine copy of every set of the sequence in
infinitely many points. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n, (A n).Infinite ∧ Bornology.IsBounded (A n)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ U : Set ℝ, IsOpen U ∧
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) U < ENNReal.ofReal ε ∧
        ∀ (n : ℕ) (x t : ℝ), t ≠ 0 → (affineCopy x t (A n) ∩ U).Infinite

-- @@ Proof
/-- The points of `A` within `1/(m+1)` of `p`, with `p` removed. -/
def shrink (A : Set ℝ) (p : ℝ) (m : ℕ) : Set ℝ :=
  (A ∩ Metric.ball p (1 / ((m : ℝ) + 1))) \ {p}

lemma acc {A : Set ℝ} (hA : A.Infinite) (hb : Bornology.IsBounded A) :
    ∃ p : ℝ, ∀ ρ : ℝ, 0 < ρ → (A ∩ Metric.ball p ρ).Infinite := by
  by_contra hcon
  have h : ∀ p : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ (A ∩ Metric.ball p ρ).Finite := by
    intro p
    by_contra hp
    apply hcon
    refine ⟨p, fun ρ hρ => ?_⟩
    by_contra hinf
    exact hp ⟨ρ, hρ, Set.not_infinite.mp hinf⟩
  choose ρ hρ hf using h
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℝ)
  have hK : IsCompact (Metric.closedBall (0 : ℝ) R) := isCompact_closedBall 0 R
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ρ x))
    (fun x _ => Metric.ball_mem_nhds x (hρ x))
  apply hA
  refine (Set.Finite.biUnion s.finite_toSet (fun x _ => hf x)).subset ?_
  intro a ha
  obtain ⟨x, hx, hax⟩ := Set.mem_iUnion₂.mp (hs (hR ha))
  exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_coe.mpr hx, ⟨ha, hax⟩⟩

lemma zoom {T E : Set ℝ}
    (hE : MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (hpos : 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E)
    (hno : ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t T ⊆ E))
    (c : ℝ) {δ : ENNReal} (hδ : δ ≠ 0) :
    ∃ B : Set ℝ, (MeasureTheory.volume : MeasureTheory.Measure ℝ) B ≤ δ ∧
      ∀ x t : ℝ, t ≠ 0 → affineCopy x t T ⊆ Metric.closedBall c 1 →
        ∃ y ∈ affineCopy x t T, y ∈ B := by
  obtain ⟨E', hsub, hmeas, hae⟩ := hE.exists_measurable_subset_ae_eq
  have hpos' : (MeasureTheory.volume : MeasureTheory.Measure ℝ) E' ≠ 0 := by
    rw [MeasureTheory.measure_congr hae]
    exact hpos.ne'
  have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) hmeas.compl
  have hex : ∃ z ∈ E', Filter.Tendsto
      (fun r : ℝ => (MeasureTheory.volume : MeasureTheory.Measure ℝ)
          (E'ᶜ ∩ Metric.closedBall z r) /
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Metric.closedBall z r))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ENNReal)) := by
    by_contra hcon
    apply hpos'
    refine MeasureTheory.measure_mono_null (fun z hz => ?_) (MeasureTheory.ae_iff.mp hd)
    intro hP
    have hP' : Filter.Tendsto
      (fun r : ℝ => (MeasureTheory.volume : MeasureTheory.Measure ℝ)
          (E'ᶜ ∩ Metric.closedBall z r) /
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Metric.closedBall z r))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((E'ᶜ).indicator (1 : ℝ → ENNReal) z)) := hP
    have h0 : (E'ᶜ).indicator (1 : ℝ → ENNReal) z = 0 := by
      simp [Set.indicator, hz]
    rw [h0] at hP'
    exact hcon ⟨z, hz, hP'⟩
  obtain ⟨z, _, hlim⟩ := hex
  have h2pos : ENNReal.ofReal 2 ≠ 0 := (ENNReal.ofReal_pos.mpr two_pos).ne'
  have h2top : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨η, hηdef⟩ : ∃ η : ENNReal, η = δ / ENNReal.ofReal 2 := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact ENNReal.div_pos hδ h2top
  have hη2 : η * ENNReal.ofReal 2 = δ := by
    rw [hηdef]
    exact ENNReal.div_mul_cancel h2pos h2top
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (E'ᶜ ∩ Metric.closedBall z r) /
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Metric.closedBall z r) < η := by
    first
      | exact hlim.eventually_lt_const hη
      | exact hlim.eventually (gt_mem_nhds hη)
      | exact hlim (Iio_mem_nhds hη)
  have hev2 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hr
  obtain ⟨r, hrη, hr⟩ := (hev.and hev2).exists
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Metric.closedBall z r)
      = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_closedBall]
  rw [hvol] at hrη
  have h2r : ENNReal.ofReal (2 * r) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos two_pos hr)).ne'
  have hS : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (E'ᶜ ∩ Metric.closedBall z r)
      ≤ η * ENNReal.ofReal (2 * r) :=
    (ENNReal.div_le_iff h2r ENNReal.ofReal_ne_top).mp hrη.le
  have hcancel : |r⁻¹| * (2 * r) = 2 := by
    have hr0 : r ≠ 0 := hr.ne'
    rw [abs_of_pos (inv_pos.mpr hr)]
    field_simp
  refine ⟨(fun v : ℝ => r * v) ⁻¹' ((fun w : ℝ => (z - r * c) + w) ⁻¹'
    (E'ᶜ ∩ Metric.closedBall z r)), ?_, ?_⟩
  · rw [Real.volume_preimage_mul_left hr.ne', MeasureTheory.measure_preimage_add]
    calc ENNReal.ofReal |r⁻¹| *
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (E'ᶜ ∩ Metric.closedBall z r)
        ≤ ENNReal.ofReal |r⁻¹| * (η * ENNReal.ofReal (2 * r)) := by
          gcongr
      _ = η * ENNReal.ofReal 2 := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (abs_nonneg r⁻¹), hcancel]
      _ = δ := hη2
      _ ≤ δ := le_refl δ
  · intro x t ht hJ
    by_contra hcon
    apply hno (z - r * c + r * x) (r * t) (mul_ne_zero hr.ne' ht)
    rintro _ ⟨a, ha, rfl⟩
    have hy : x + t * a ∈ affineCopy x t T := ⟨a, ha, rfl⟩
    have hb := hJ hy
    rw [Metric.mem_closedBall, Real.dist_eq] at hb
    by_contra hnot
    apply hcon
    refine ⟨x + t * a, hy, ?_⟩
    show (z - r * c) + r * (x + t * a) ∈ E'ᶜ ∩ Metric.closedBall z r
    have heq : (z - r * c) + r * (x + t * a) = z - r * c + r * x + r * t * a := by ring
    constructor
    · intro h
      apply hnot
      have h' := hsub h
      rw [heq] at h'
      exact h'
    · rw [Metric.mem_closedBall, Real.dist_eq]
      have h1 : (z - r * c) + r * (x + t * a) - z = r * (x + t * a - c) := by ring
      rw [h1, abs_mul, abs_of_pos hr]
      calc r * |x + t * a - c| ≤ r * 1 := mul_le_mul_of_nonneg_left hb hr.le
        _ = r := mul_one r

theorem main : Hypothesis → Result := by
  intro H A hA ε hε
  have hacc : ∀ n, ∃ p : ℝ, ∀ ρ : ℝ, 0 < ρ → (A n ∩ Metric.ball p ρ).Infinite :=
    fun n => acc (hA n).1 (hA n).2
  choose p hp using hacc
  have hT : ∀ (n m : ℕ), (shrink (A n) (p n) m).Infinite := by
    intro n m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact (hp n _ hm).diff (Set.finite_singleton _)
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨d, hd0, hdsum⟩ := ENNReal.exists_pos_sum_of_countable' hε' (ℕ × ℤ × ℕ)
  have hB : ∀ i : ℕ × ℤ × ℕ, ∃ B : Set ℝ,
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) B ≤ d i ∧
      ∀ x t : ℝ, t ≠ 0 →
        affineCopy x t (shrink (A i.1) (p i.1) i.2.2) ⊆ Metric.closedBall (i.2.1 : ℝ) 1 →
        ∃ y ∈ affineCopy x t (shrink (A i.1) (p i.1) i.2.2), y ∈ B := by
    intro i
    obtain ⟨E, h1, h2, h3⟩ := H (shrink (A i.1) (p i.1) i.2.2) (hT i.1 i.2.2)
    exact zoom h1 h2 h3 (i.2.1 : ℝ) (hd0 i).ne'
  choose B hBv hBh using hB
  have hsum : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ i, B i)
      < ENNReal.ofReal ε :=
    lt_of_le_of_lt
      ((MeasureTheory.measure_iUnion_le B).trans (ENNReal.tsum_le_tsum hBv)) hdsum
  obtain ⟨U, hBU, hUo, hUv⟩ := Set.exists_isOpen_lt_of_lt (⋃ i, B i) (ENNReal.ofReal ε) hsum
  refine ⟨U, hUo, hUv, ?_⟩
  intro n x t ht
  by_contra hinf
  have hfin : (affineCopy x t (A n) ∩ U).Finite := Set.not_infinite.mp hinf
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x + t * p n := ⟨_, rfl⟩
  have hfin' : ((affineCopy x t (A n) ∩ U) \ {y}).Finite := hfin.subset Set.diff_subset
  have hymem : y ∈ ((affineCopy x t (A n) ∩ U) \ {y})ᶜ := by
    intro h
    exact h.2 (Set.mem_singleton y)
  have hnb : ((affineCopy x t (A n) ∩ U) \ {y})ᶜ ∈ nhds y :=
    hfin'.isClosed.isOpen_compl.mem_nhds hymem
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnb
  obtain ⟨κ, hκ, hκρ, hκh⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ ρ ∧ κ ≤ 1 / 2 :=
    ⟨min ρ (1 / 2), lt_min hρ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have htpos : 0 < |t| := abs_pos.mpr ht
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hκ htpos)
  have hclose : ∀ w ∈ affineCopy x t (shrink (A n) (p n) m), |w - y| < κ := by
    rintro w ⟨a, ha, haw⟩
    have haw' : x + t * a = w := haw
    have ha' : a ∈ (A n ∩ Metric.ball (p n) (1 / ((m : ℝ) + 1))) \ {p n} := ha
    have had := ha'.1.2
    rw [Metric.mem_ball, Real.dist_eq] at had
    have h1 : w - y = t * (a - p n) := by
      rw [← haw', hy]
      ring
    rw [h1, abs_mul]
    have htne : |t| ≠ 0 := htpos.ne'
    calc |t| * |a - p n| < |t| * (κ / |t|) :=
          mul_lt_mul_of_pos_left (had.trans hm) htpos
      _ = κ := by field_simp
  have hsub : affineCopy x t (shrink (A n) (p n) m)
      ⊆ Metric.closedBall ((round y : ℤ) : ℝ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, Real.dist_eq]
    have a1 := hclose w hw
    have a2 := abs_sub_round y
    have a3 := abs_sub_le w y ((round y : ℤ) : ℝ)
    linarith
  have hit : ∃ w ∈ affineCopy x t (shrink (A n) (p n) m), w ∈ B (n, round y, m) :=
    hBh (n, round y, m) x t ht hsub
  obtain ⟨w, hw, hwB⟩ := hit
  have hwU : w ∈ U := hBU (Set.mem_iUnion.mpr ⟨_, hwB⟩)
  have hwball : w ∈ Metric.ball y ρ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le (hclose w hw) hκρ
  have hout := hball hwball
  obtain ⟨a, ha, haw⟩ := hw
  have haw' : x + t * a = w := haw
  have ha' : a ∈ (A n ∩ Metric.ball (p n) (1 / ((m : ℝ) + 1))) \ {p n} := ha
  have hwy : w ∉ ({y} : Set ℝ) := by
    intro h
    have h' : w = y := Set.mem_singleton_iff.mp h
    have h0 : t * (a - p n) = 0 := by
      rw [← haw', hy] at h'
      linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact ht h1
    · exact ha'.2 (Set.mem_singleton_iff.mpr (sub_eq_zero.mp h1))
  have hwA : w ∈ affineCopy x t (A n) := ⟨a, ha'.1.1, haw⟩
  exact hout ⟨⟨hwA, hwU⟩, hwy⟩

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  have hIcc : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    simp
  by_cases hb : Bornology.IsBounded A
  · obtain ⟨U, hUo, hUv, hU⟩ := hR (fun _ => A) (fun _ => ⟨hA, hb⟩) 1 one_pos
    rw [ENNReal.ofReal_one] at hUv
    refine ⟨Set.Icc (0 : ℝ) 1 \ U,
      (measurableSet_Icc.diff hUo.measurableSet).nullMeasurableSet, ?_, ?_⟩
    · rw [pos_iff_ne_zero]
      intro h0
      have hcov : Set.Icc (0 : ℝ) 1 ⊆ (Set.Icc (0 : ℝ) 1 \ U) ∪ U := by
        intro u hu
        by_cases huU : u ∈ U
        · exact Or.inr huU
        · exact Or.inl ⟨hu, huU⟩
      have hle : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0 : ℝ) 1)
          ≤ (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0 : ℝ) 1 \ U)
            + (MeasureTheory.volume : MeasureTheory.Measure ℝ) U :=
        (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_union_le _ _)
      rw [h0, zero_add, hIcc] at hle
      exact absurd hUv (not_lt.mpr hle)
    · intro x t ht hsub
      obtain ⟨w, hw1, hw2⟩ := (hU 0 x t ht).nonempty
      exact (hsub hw1).2 hw2
  · refine ⟨Set.Icc (0 : ℝ) 1, measurableSet_Icc.nullMeasurableSet, ?_, ?_⟩
    · rw [hIcc]
      exact zero_lt_one
    · intro x t ht hsub
      apply hb
      refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (1 + |x|) / |t|)).subset ?_
      intro a ha
      have hmem : x + t * a ∈ affineCopy x t A := ⟨a, ha, rfl⟩
      have h : x + t * a ∈ Set.Icc (0 : ℝ) 1 := hsub hmem
      have h1 : 0 ≤ x + t * a := h.1
      have h2 : x + t * a ≤ 1 := h.2
      have h3 := neg_abs_le x
      have h4 := le_abs_self x
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, le_div_iff₀ (abs_pos.mpr ht),
        ← abs_mul, abs_le]
      constructor
      · linarith [mul_comm a t]
      · linarith [mul_comm a t]
