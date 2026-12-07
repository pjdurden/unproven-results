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
def Result : Prop :=
  ∀ L : List (Set ℝ), (∀ A ∈ L, A.Infinite) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ A ∈ L, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Proof
open MeasureTheory

lemma copy_translate {x t c : ℝ} {A F : Set ℝ}
    (h : affineCopy x t A ⊆ (fun z => c + z) ⁻¹' F) : affineCopy (c + x) t A ⊆ F := by
  rintro y ⟨a, ha, rfl⟩
  have h' := h ⟨a, ha, rfl⟩
  simp only [Set.mem_preimage] at h'
  simpa [add_assoc] using h'

lemma vol_translate (c : ℝ) (X : Set ℝ) :
    (volume : Measure ℝ) ((fun z => c + z) ⁻¹' X) = volume X := by
  first
  | exact measure_preimage_add _ _ _
  | simp

lemma translate_ball_sub (c r : ℝ) (X : Set ℝ) :
    (fun z => c + z) ⁻¹' (X ∩ Metric.closedBall c r) ⊆ Metric.closedBall 0 r := by
  intro z hz
  simp only [Set.mem_preimage, Set.mem_inter_iff] at hz
  have h := hz.2
  rw [Metric.mem_closedBall, Real.dist_eq] at h ⊢
  simpa using h

lemma density_pt {F : Set ℝ} (hF : (volume : Measure ℝ) F ≠ 0) :
    ∃ p : ℝ, ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0),
      ENNReal.ofReal r < (volume : Measure ℝ) (F ∩ Metric.closedBall p r) := by
  have h := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) F
  have hne : (volume : Measure ℝ).restrict F ≠ 0 := fun h0 => hF (Measure.restrict_eq_zero.1 h0)
  haveI : (ae ((volume : Measure ℝ).restrict F)).NeBot := ae_neBot.2 hne
  obtain ⟨p, hp⟩ := h.exists
  refine ⟨p, ?_⟩
  have h1 : ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0),
      ENNReal.ofReal (1/2) < (volume : Measure ℝ) (F ∩ Metric.closedBall p r) /
        (volume : Measure ℝ) (Metric.closedBall p r) :=
    hp.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.2 (by norm_num)))
  filter_upwards [h1, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0:ℝ) < r := hr0
  rw [Real.volume_closedBall] at hr
  have hne : ENNReal.ofReal (2*r) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)] at hr
  rw [← ENNReal.ofReal_mul (by norm_num)] at hr
  convert hr using 2
  ring

lemma pair_inter {F G : Set ℝ} (hF : MeasurableSet F) (hG : MeasurableSet G)
    (hF0 : (volume : Measure ℝ) F ≠ 0) (hG0 : (volume : Measure ℝ) G ≠ 0) :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < (volume : Measure ℝ) E ∧ ∃ a b : ℝ,
      E ⊆ (fun z => a + z) ⁻¹' F ∧ E ⊆ (fun z => b + z) ⁻¹' G := by
  obtain ⟨p, hp⟩ := density_pt hF0
  obtain ⟨q, hq⟩ := density_pt hG0
  obtain ⟨r, ⟨hpr, hqr⟩, hr0⟩ := ((hp.and hq).and self_mem_nhdsWithin).exists
  have hr : (0:ℝ) < r := hr0
  have hSm : MeasurableSet ((fun z => p + z) ⁻¹' (F ∩ Metric.closedBall p r)) :=
    (hF.inter measurableSet_closedBall).preimage (measurable_const_add p)
  have hTm : MeasurableSet ((fun z => q + z) ⁻¹' (G ∩ Metric.closedBall q r)) :=
    (hG.inter measurableSet_closedBall).preimage (measurable_const_add q)
  have hSv : ENNReal.ofReal r <
      (volume : Measure ℝ) ((fun z => p + z) ⁻¹' (F ∩ Metric.closedBall p r)) := by
    rw [vol_translate]; exact hpr
  have hTv : ENNReal.ofReal r <
      (volume : Measure ℝ) ((fun z => q + z) ⁻¹' (G ∩ Metric.closedBall q r)) := by
    rw [vol_translate]; exact hqr
  have hsub : (fun z => p + z) ⁻¹' (F ∩ Metric.closedBall p r) ∪
      (fun z => q + z) ⁻¹' (G ∩ Metric.closedBall q r) ⊆ Metric.closedBall 0 r :=
    Set.union_subset (translate_ball_sub p r F) (translate_ball_sub q r G)
  refine ⟨(fun z => p + z) ⁻¹' (F ∩ Metric.closedBall p r) ∩
      (fun z => q + z) ⁻¹' (G ∩ Metric.closedBall q r), hSm.inter hTm, ?_, p, q, ?_, ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    have hu := measure_union_add_inter
      ((fun z => p + z) ⁻¹' (F ∩ Metric.closedBall p r)) hTm (μ := (volume : Measure ℝ))
    rw [h0, add_zero] at hu
    have h1 : (volume : Measure ℝ) ((fun z => p + z) ⁻¹' (F ∩ Metric.closedBall p r) ∪
        (fun z => q + z) ⁻¹' (G ∩ Metric.closedBall q r)) ≤ ENNReal.ofReal (2*r) := by
      rw [← Real.volume_closedBall 0 r]; exact measure_mono hsub
    have h2 : ENNReal.ofReal (2*r) = ENNReal.ofReal r + ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
    have h3 := ENNReal.add_lt_add hSv hTv
    rw [← h2, ← hu] at h3
    exact absurd h1 (not_le.2 h3)
  · intro z hz
    exact hz.1.1
  · intro z hz
    exact hz.2.1

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro H L
  induction L with
  | nil => intro _; exact ⟨Set.univ, MeasurableSet.univ, by simp, by simp⟩
  | cons A L ih =>
    intro hL
    obtain ⟨E1, hE1m, hE1p, hE1⟩ := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
    obtain ⟨E0, hE0m, hE0p, hE0⟩ := H A (hL A (List.mem_cons_self ..))
    obtain ⟨F, hFsub, hFm, hFae⟩ := hE0m.exists_measurable_subset_ae_eq
    have hF0 : (volume : Measure ℝ) F ≠ 0 := by
      rw [measure_congr hFae]; exact hE0p.ne'
    obtain ⟨E, hEm, hEp, a, b, ha, hb⟩ := pair_inter hFm hE1m hF0 hE1p.ne'
    refine ⟨E, hEm, hEp, ?_⟩
    intro B hB x t ht hsub
    rcases List.mem_cons.1 hB with rfl | hB
    · exact hE0 (a + x) t ht ((copy_translate (hsub.trans ha)).trans hFsub)
    · exact hE1 B hB (b + x) t ht (copy_translate (hsub.trans hb))

theorem reverse : Result → Hypothesis := by
  unfold Result Hypothesis
  intro R A hA
  obtain ⟨E, hEm, hEp, hE⟩ := R [A] (by simpa using hA)
  exact ⟨E, hEm.nullMeasurableSet, hEp, hE A (List.mem_singleton_self A)⟩
