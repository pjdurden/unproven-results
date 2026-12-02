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
/-- A single measurable set of nearly full measure in `[0,1]` avoids affine copies
`x + t A_k` (`t ≠ 0`) of every member of a countable family of infinite sets. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ k, (A k).Infinite) → ∀ ε : ENNReal, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (0:ℝ) 1 ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0:ℝ) 1 \ E) < ε ∧
      ∀ k, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t (A k) ⊆ E)

-- @@ Proof
open MeasureTheory Set Filter Topology Metric

lemma local_full (A S : Set ℝ) (hS : MeasurableSet S) (hpos : 0 < volume S)
    (hav : ∀ x t : ℝ, t ≠ 0 → ¬ affineCopy x t A ⊆ S) (δ : ENNReal) (hδ : 0 < δ) :
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Icc (0:ℝ) 1 ∧ volume (Icc (0:ℝ) 1 \ F) < δ ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ affineCopy x t A ⊆ F := by
  have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure ℝ) hS
  have hne : (volume : Measure ℝ).restrict S ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact hpos.ne'
  have : (ae ((volume : Measure ℝ).restrict S)).NeBot := ae_neBot.2 hne
  obtain ⟨x, hx, hxS⟩ := ((ae_restrict_of_ae hdens).and (ae_restrict_mem hS)).exists
  have hind : S.indicator (1 : ℝ → ENNReal) x = 1 := by simp [hxS]
  rw [hind] at hx
  have h1 : (1 : ENNReal) - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne'
  have hB : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hev := (hx.eventually (lt_mem_nhds h1)).and hB
  obtain ⟨r, hr1, hr⟩ := hev.exists
  have hr1' : 1 - δ < volume (closedBall x r ∩ S) / volume (closedBall x r) := by
    rw [Set.inter_comm]; exact hr1
  have h2r : (0:ℝ) < 2 * r := mul_pos two_pos hr
  have hm0 : volume (closedBall x r) ≠ 0 := by
    rw [Real.volume_closedBall, Ne, ENNReal.ofReal_eq_zero, not_le]; exact h2r
  have hmtop : volume (closedBall x r) ≠ ⊤ := by
    rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
  have hsplit : volume (closedBall x r ∩ S) + volume (closedBall x r \ S)
      = volume (closedBall x r) := measure_inter_add_diff _ hS
  have hpq : volume (closedBall x r ∩ S) / volume (closedBall x r)
      + volume (closedBall x r \ S) / volume (closedBall x r) = 1 := by
    rw [ENNReal.div_add_div_same, hsplit, ENNReal.div_self hm0 hmtop]
  have hqtop : volume (closedBall x r \ S) / volume (closedBall x r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hpq]; exact le_add_self)
  have hp : volume (closedBall x r ∩ S) / volume (closedBall x r)
      = 1 - volume (closedBall x r \ S) / volume (closedBall x r) :=
    ENNReal.eq_sub_of_add_eq hqtop hpq
  have hq : volume (closedBall x r \ S) / volume (closedBall x r) < δ := by
    by_contra hle
    push_neg at hle
    have h3 := tsub_le_tsub_left hle 1
    rw [← hp] at h3
    exact absurd hr1' (not_lt.2 h3)
  have hscale : volume ((fun u : ℝ => x - r + 2 * r * u) ⁻¹' (closedBall x r \ S))
      = volume (closedBall x r \ S) / volume (closedBall x r) := by
    have e : ((fun u : ℝ => x - r + 2 * r * u) ⁻¹' (closedBall x r \ S))
        = (fun u : ℝ => (2 * r) * u) ⁻¹' ((fun v : ℝ => (x - r) + v) ⁻¹' (closedBall x r \ S)) :=
      rfl
    rw [e, Real.volume_preimage_mul_left h2r.ne', measure_preimage_add,
      abs_of_pos (inv_pos.2 h2r), ENNReal.ofReal_inv_of_pos h2r, Real.volume_closedBall,
      div_eq_mul_inv, mul_comm]
  have hsubset : Icc (0:ℝ) 1 \ (Icc 0 1 ∩ (fun u : ℝ => x - r + 2 * r * u) ⁻¹' S)
      ⊆ (fun u : ℝ => x - r + 2 * r * u) ⁻¹' (closedBall x r \ S) := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hb : x - r + 2 * r * u ∈ closedBall x r := by
      rw [Real.closedBall_eq_Icc]
      constructor <;> nlinarith [mul_nonneg hr.le hu1.1, mul_nonneg hr.le (sub_nonneg.2 hu1.2)]
    exact ⟨hb, fun hs => hu2 ⟨hu1, hs⟩⟩
  refine ⟨Icc 0 1 ∩ (fun u : ℝ => x - r + 2 * r * u) ⁻¹' S, ?_, Set.inter_subset_left, ?_, ?_⟩
  · exact measurableSet_Icc.inter
      (hS.preimage (by fun_prop : Measurable fun u : ℝ => x - r + 2 * r * u))
  · calc volume (Icc (0:ℝ) 1 \ (Icc 0 1 ∩ (fun u : ℝ => x - r + 2 * r * u) ⁻¹' S))
        ≤ volume ((fun u : ℝ => x - r + 2 * r * u) ⁻¹' (closedBall x r \ S)) :=
          measure_mono hsubset
      _ = volume (closedBall x r \ S) / volume (closedBall x r) := hscale
      _ < δ := hq
  · intro v s hs hsub
    apply hav (x - r + 2 * r * v) (2 * r * s) (mul_ne_zero h2r.ne' hs)
    intro y hy
    rw [affineCopy, Set.mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    have h4 : v + s * a ∈ Icc (0:ℝ) 1 ∩ (fun u : ℝ => x - r + 2 * r * u) ⁻¹' S :=
      hsub (Set.mem_image_of_mem _ ha)
    have h5 : x - r + 2 * r * (v + s * a) ∈ S := h4.2
    have e : x - r + 2 * r * v + 2 * r * s * a = x - r + 2 * r * (v + s * a) := by ring
    show x - r + 2 * r * v + 2 * r * s * a ∈ S
    rw [e]; exact h5

theorem main : Hypothesis → Result := by
  intro hyp A hA ε hε
  obtain ⟨ε', hε'pos, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  have hF : ∀ k, ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Icc (0:ℝ) 1 ∧
      volume (Icc (0:ℝ) 1 \ F) < (ε' k : ENNReal) ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ affineCopy x t (A k) ⊆ F := by
    intro k
    obtain ⟨E, hEm, hEpos, hEav⟩ := hyp (A k) (hA k)
    obtain ⟨S, hSE, hSm, hae⟩ := hEm.exists_measurable_subset_ae_eq
    exact local_full (A k) S hSm (by rw [measure_congr hae]; exact hEpos)
      (fun x t ht hsub => hEav x t ht (hsub.trans hSE)) (ε' k) (ENNReal.coe_pos.2 (hε'pos k))
  choose F hFm hFsub hFvol hFav using hF
  refine ⟨⋂ k, F k, MeasurableSet.iInter hFm, (Set.iInter_subset F 0).trans (hFsub 0), ?_, ?_⟩
  · calc volume (Icc (0:ℝ) 1 \ ⋂ k, F k) = volume (⋃ k, Icc (0:ℝ) 1 \ F k) := by
          rw [Set.sdiff_iInter]
      _ ≤ ∑' k, volume (Icc (0:ℝ) 1 \ F k) := measure_iUnion_le _
      _ ≤ ∑' k, (ε' k : ENNReal) := ENNReal.tsum_le_tsum fun k => (hFvol k).le
      _ < ε := hsum
  · intro k x t ht h
    exact hFav k x t ht (h.trans (Set.iInter_subset F k))

theorem reverse : Result → Hypothesis := by
  intro h A hA
  obtain ⟨E, hEm, _, hvol, hav⟩ := h (fun _ => A) (fun _ => hA) 1 zero_lt_one
  refine ⟨E, hEm.nullMeasurableSet, ?_, fun x t ht => hav 0 x t ht⟩
  rw [pos_iff_ne_zero]
  intro h0
  have h1 : volume (Icc (0:ℝ) 1) ≤ volume E + volume (Icc (0:ℝ) 1 \ E) := by
    calc volume (Icc (0:ℝ) 1) ≤ volume (E ∪ (Icc (0:ℝ) 1 \ E)) :=
          measure_mono (fun u hu => by
            by_cases hE : u ∈ E
            · exact Or.inl hE
            · exact Or.inr ⟨hu, hE⟩)
      _ ≤ volume E + volume (Icc (0:ℝ) 1 \ E) := measure_union_le _ _
  rw [Real.volume_Icc, h0, zero_add] at h1
  have h2 := h1.trans_lt hvol
  simp at h2
