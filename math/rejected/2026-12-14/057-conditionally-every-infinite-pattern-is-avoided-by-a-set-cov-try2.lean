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
/-- For every infinite set `A` of reals and every `ε > 0`, there is a Borel set `E ⊆ [0,1]`
missing less than `ε` of `[0,1]`, such that every affine copy `x + t A` (`t ≠ 0`) has
infinitely many points outside `E`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ ε : ℝ, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc 0 1 ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0:ℝ) 1 \ E) < ENNReal.ofReal ε ∧
      ∀ x t : ℝ, t ≠ 0 → (affineCopy x t A \ E).Infinite

-- @@ Proof
open MeasureTheory Filter Topology

lemma dense_rescale (E : Set ℝ) (hE : MeasurableSet E) (hpos : 0 < volume E)
    (δ : ENNReal) (hδ : 0 < δ) (hδtop : δ ≠ ⊤) :
    ∃ a c : ℝ, c ≠ 0 ∧ volume (Set.Icc (0:ℝ) 1 \ (fun u => a + c * u) ⁻¹' E) < δ := by
  have hne : (volume : Measure ℝ).restrict E ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact hpos.ne'
  haveI : (ae ((volume : Measure ℝ).restrict E)).NeBot := ae_neBot.mpr hne
  obtain ⟨x, hx⟩ := (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) E).exists
  have hlt : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne'
  obtain ⟨r, hr1, hr0⟩ :=
    ((hx.eventually (lt_mem_nhds hlt)).and eventually_mem_nhdsWithin).exists
  have hr0' : (0:ℝ) < r := hr0
  have hr1' : 1 - δ < volume (E ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) := hr1
  have h2r : (0:ℝ) < 2 * r := by linarith
  rw [Real.volume_closedBall, Real.closedBall_eq_Icc] at hr1'
  refine ⟨x - r, 2 * r, h2r.ne', ?_⟩
  have hset : Set.Icc (0:ℝ) 1 \ (fun u => (x - r) + (2 * r) * u) ⁻¹' E
      = (fun u => (2 * r) * u) ⁻¹' ((fun v => (x - r) + v) ⁻¹' (Set.Icc (x - r) (x + r) \ E)) := by
    ext u
    simp only [Set.mem_diff, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, hE'⟩
      exact ⟨⟨by nlinarith [mul_nonneg hr0'.le h0], by nlinarith [mul_le_mul_of_nonneg_left h1 hr0'.le]⟩, hE'⟩
    · rintro ⟨⟨h0, h1⟩, hE'⟩
      refine ⟨⟨?_, ?_⟩, hE'⟩
      · by_contra hc
        push_neg at hc
        nlinarith [mul_pos hr0' (neg_pos.mpr hc)]
      · by_contra hc
        push_neg at hc
        nlinarith [mul_pos hr0' (sub_pos.mpr hc)]
  rw [hset, Real.volume_preimage_mul_left h2r.ne', measure_preimage_add]
  rw [abs_of_pos (inv_pos.mpr h2r), ENNReal.ofReal_inv_of_pos h2r]
  set m := ENNReal.ofReal (2 * r) with hm
  have hm0 : m ≠ 0 := (ENNReal.ofReal_pos.mpr h2r).ne'
  have hmtop : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum : volume (E ∩ Set.Icc (x - r) (x + r)) + volume (Set.Icc (x - r) (x + r) \ E) = m := by
    rw [Set.inter_comm, measure_inter_add_diff _ hE, Real.volume_Icc, hm]
    congr 1
    ring
  by_contra hc
  push_neg at hc
  have h3 : volume (E ∩ Set.Icc (x - r) (x + r)) / m + δ ≤ 1 := by
    calc volume (E ∩ Set.Icc (x - r) (x + r)) / m + δ
        ≤ volume (E ∩ Set.Icc (x - r) (x + r)) / m
            + m⁻¹ * volume (Set.Icc (x - r) (x + r) \ E) := by gcongr
      _ = 1 := by
        rw [div_eq_mul_inv, mul_comm m⁻¹, ← add_mul, hsum, ENNReal.mul_inv_cancel hm0 hmtop]
  have h4 := ENNReal.le_sub_of_add_le_right hδtop h3
  exact absurd hr1' (not_lt.mpr h4)

theorem main : Hypothesis → Result := by
  intro hH A hA ε hε
  obtain ⟨g, hg, hgA⟩ : ∃ g : ℕ → ℝ, Function.Injective g ∧ ∀ k, g k ∈ A :=
    ⟨fun n => (Set.Infinite.natEmbedding A hA n : ℝ),
      fun k l hkl => (Set.Infinite.natEmbedding A hA).injective (Subtype.ext hkl),
      fun k => (Set.Infinite.natEmbedding A hA k).2⟩
  have hTinf : ∀ n : ℕ, (g '' Set.Ici n).Infinite := fun n =>
    (Set.infinite_image_iff (fun a _ b _ hab => hg hab)).mpr (Set.Ici_infinite n)
  choose E0 hE0m hE0pos hE0av using fun n : ℕ => hH (g '' Set.Ici n) (hTinf n)
  choose M hMsub hMmeas hMae using fun n => (hE0m n).exists_measurable_subset_ae_eq
  have hMpos : ∀ n, 0 < volume (M n) := fun n => by
    rw [measure_congr (hMae n)]; exact hE0pos n
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.mpr hε).ne' ℕ
  choose a c hc0 hsmall using fun n =>
    dense_rescale (M n) (hMmeas n) (hMpos n) (δ n) (ENNReal.coe_pos.mpr (hδpos n)) ENNReal.coe_ne_top
  refine ⟨Set.Icc 0 1 ∩ ⋂ n, (fun u => a n + c n * u) ⁻¹' M n, ?_, Set.inter_subset_left, ?_, ?_⟩
  · exact measurableSet_Icc.inter (MeasurableSet.iInter fun n => (hMmeas n).preimage (by fun_prop))
  · calc volume (Set.Icc (0:ℝ) 1 \ (Set.Icc 0 1 ∩ ⋂ n, (fun u => a n + c n * u) ⁻¹' M n))
        ≤ volume (⋃ n, Set.Icc (0:ℝ) 1 \ (fun u => a n + c n * u) ⁻¹' M n) := by
          apply measure_mono
          intro u hu
          obtain ⟨hu1, hu2⟩ := hu
          rw [Set.mem_iUnion]
          by_contra hno
          exact hu2 ⟨hu1, Set.mem_iInter.mpr fun n =>
            Classical.byContradiction fun hn => hno ⟨n, hu1, hn⟩⟩
      _ ≤ ∑' n, volume (Set.Icc (0:ℝ) 1 \ (fun u => a n + c n * u) ⁻¹' M n) :=
          measure_iUnion_le _
      _ ≤ ∑' n, (δ n : ENNReal) := ENNReal.tsum_le_tsum fun n => (hsmall n).le
      _ < ENNReal.ofReal ε := hδsum
  · intro x t ht
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hinj : Function.Injective (fun k => x + t * g k) := fun k l hkl =>
      hg (mul_left_cancel₀ ht (add_left_cancel (show x + t * g k = x + t * g l from hkl)))
    have hS : {k : ℕ | x + t * g k ∉ Set.Icc (0:ℝ) 1 ∩ ⋂ n, (fun u => a n + c n * u) ⁻¹' M n}.Finite := by
      have hpre := Set.Finite.preimage (f := fun k : ℕ => x + t * g k)
        (fun k _ l _ hkl => hinj hkl) hfin
      refine hpre.subset ?_
      intro k hk
      show x + t * g k ∈ affineCopy x t A \ (Set.Icc (0:ℝ) 1 ∩ ⋂ n, (fun u => a n + c n * u) ⁻¹' M n)
      refine ⟨?_, hk⟩
      unfold affineCopy
      exact ⟨g k, hgA k, rfl⟩
    obtain ⟨N, hN⟩ := hS.bddAbove
    have hall : ∀ k, N + 1 ≤ k →
        x + t * g k ∈ Set.Icc (0:ℝ) 1 ∩ ⋂ n, (fun u => a n + c n * u) ⁻¹' M n := by
      intro k hk
      by_contra hkE
      have := hN (show k ∈ {k : ℕ | x + t * g k ∉
        Set.Icc (0:ℝ) 1 ∩ ⋂ n, (fun u => a n + c n * u) ⁻¹' M n} from hkE)
      omega
    refine hE0av (N + 1) (a (N + 1) + c (N + 1) * x) (c (N + 1) * t)
      (mul_ne_zero (hc0 _) ht) ?_
    intro y hy
    unfold affineCopy at hy
    obtain ⟨z, ⟨k, hk, rfl⟩, rfl⟩ := hy
    have hkE := hall k hk
    have h1 : a (N + 1) + c (N + 1) * (x + t * g k) ∈ M (N + 1) :=
      Set.mem_iInter.mp hkE.2 (N + 1)
    have h2 := hMsub (N + 1) h1
    have h3 : a (N + 1) + c (N + 1) * x + c (N + 1) * t * g k
        = a (N + 1) + c (N + 1) * (x + t * g k) := by ring
    show a (N + 1) + c (N + 1) * x + c (N + 1) * t * g k ∈ E0 (N + 1)
    rw [h3]
    exact h2

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨E, hEm, _hEsub, hsmall, hav⟩ := hR A hA (1/2) (by norm_num)
  refine ⟨E, hEm.nullMeasurableSet, ?_, fun x t ht hsub => ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    have h1 : volume (Set.Icc (0:ℝ) 1) ≤ volume E + volume (Set.Icc (0:ℝ) 1 \ E) := by
      calc volume (Set.Icc (0:ℝ) 1) ≤ volume (E ∪ (Set.Icc (0:ℝ) 1 \ E)) :=
            measure_mono (by rw [Set.union_diff_self]; exact Set.subset_union_right)
        _ ≤ _ := measure_union_le _ _
    rw [Real.volume_Icc, h0, zero_add] at h1
    have h2 := h1.trans_lt hsmall
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at h2
    norm_num at h2
  · obtain ⟨y, hy1, hy2⟩ := (hav x t ht).nonempty
    exact hy2 (hsub hy1)
