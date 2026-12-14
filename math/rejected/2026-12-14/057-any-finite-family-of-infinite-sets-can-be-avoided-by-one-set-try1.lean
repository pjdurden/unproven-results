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
/-- Any finite list of infinite sets of reals can be avoided simultaneously:
one measurable set of positive Lebesgue measure contains no affine copy
`x + t A` (`t ≠ 0`) of any set `A` in the list. -/
def Result : Prop :=
  ∀ L : List (Set ℝ), (∀ A ∈ L, A.Infinite) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ A ∈ L, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Proof
open MeasureTheory

lemma avoid_preimage_add {F A : Set ℝ} (y : ℝ)
    (hF : ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ F)) :
    ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ (fun z => z + y) ⁻¹' F) := by
  intro x t ht hsub
  apply hF (x + y) t ht
  intro z hz
  simp only [affineCopy, Set.mem_image] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  have hm : x + t * a ∈ affineCopy x t A := Set.mem_image_of_mem _ ha
  have h1 : x + t * a ∈ (fun z => z + y) ⁻¹' F := hsub hm
  simp only [Set.mem_preimage] at h1
  have h2 : x + y + t * a = x + t * a + y := by ring
  show x + y + t * a ∈ F
  rw [h2]
  exact h1

lemma exists_shift_inter_pos {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE0 : 0 < (volume : Measure ℝ) E) (hF0 : 0 < (volume : Measure ℝ) F) :
    ∃ y : ℝ, 0 < (volume : Measure ℝ) (E ∩ (fun z => z + y) ⁻¹' F) := by
  have hmeas : Measurable (Function.uncurry fun x y : ℝ =>
      E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y)) := by
    have h1 : Measurable (fun p : ℝ × ℝ => E.indicator (1 : ℝ → ENNReal) p.1) :=
      (measurable_one.indicator hE).comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ => F.indicator (1 : ℝ → ENNReal) (p.1 + p.2)) :=
      (measurable_one.indicator hF).comp (measurable_fst.add measurable_snd)
    exact h1.mul h2
  have hswap : (∫⁻ x, ∫⁻ y, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y))
      = ∫⁻ y, ∫⁻ x, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y) :=
    lintegral_lintegral_swap hmeas.aemeasurable
  have hinner : ∀ x : ℝ, (∫⁻ y, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y))
      = E.indicator (1 : ℝ → ENNReal) x * (volume : Measure ℝ) F := by
    intro x
    have hm : Measurable (fun y : ℝ => F.indicator (1 : ℝ → ENNReal) (x + y)) :=
      (measurable_one.indicator hF).comp (measurable_const_add x)
    calc (∫⁻ y, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y))
        = E.indicator (1 : ℝ → ENNReal) x * ∫⁻ y, F.indicator (1 : ℝ → ENNReal) (x + y) :=
          lintegral_const_mul _ hm
      _ = E.indicator (1 : ℝ → ENNReal) x * ∫⁻ y, F.indicator (1 : ℝ → ENNReal) y := by
          rw [lintegral_add_left_eq_self (F.indicator (1 : ℝ → ENNReal)) x]
      _ = E.indicator (1 : ℝ → ENNReal) x * (volume : Measure ℝ) F := by
          rw [lintegral_indicator_one hF]
  have htot : (∫⁻ x, ∫⁻ y, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y))
      = (volume : Measure ℝ) E * (volume : Measure ℝ) F := by
    calc (∫⁻ x, ∫⁻ y, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y))
        = ∫⁻ x, E.indicator (1 : ℝ → ENNReal) x * (volume : Measure ℝ) F := lintegral_congr hinner
      _ = (∫⁻ x, E.indicator (1 : ℝ → ENNReal) x) * (volume : Measure ℝ) F :=
          lintegral_mul_const _ (measurable_one.indicator hE)
      _ = (volume : Measure ℝ) E * (volume : Measure ℝ) F := by
          rw [lintegral_indicator_one hE]
  have hne : (∫⁻ y, ∫⁻ x, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y)) ≠ 0 := by
    rw [← hswap, htot]
    exact mul_ne_zero hE0.ne' hF0.ne'
  have hpt : ∀ y x : ℝ, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y)
      = (E ∩ (fun z => z + y) ⁻¹' F).indicator (1 : ℝ → ENNReal) x := by
    intro y x
    by_cases hx : x ∈ E <;> by_cases hy : x + y ∈ F <;> simp [Set.indicator_apply, hx, hy]
  have hval : ∀ y : ℝ, (∫⁻ x, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y))
      = (volume : Measure ℝ) (E ∩ (fun z => z + y) ⁻¹' F) := by
    intro y
    calc _ = ∫⁻ x, (E ∩ (fun z => z + y) ⁻¹' F).indicator (1 : ℝ → ENNReal) x :=
          lintegral_congr (hpt y)
      _ = _ := lintegral_indicator_one (hE.inter (hF.preimage (measurable_add_const y)))
  by_contra hcon
  simp only [not_exists, not_lt, nonpos_iff_eq_zero] at hcon
  apply hne
  have hz : ∀ y : ℝ, (∫⁻ x, E.indicator (1 : ℝ → ENNReal) x * F.indicator (1 : ℝ → ENNReal) (x + y)) = 0 := by
    intro y
    rw [hval y]
    exact hcon y
  calc _ = ∫⁻ _y : ℝ, (0 : ENNReal) := lintegral_congr hz
    _ = 0 := lintegral_zero

lemma measurable_avoider (h : Hypothesis) {A : Set ℝ} (hA : A.Infinite) :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < (volume : Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E) := by
  obtain ⟨E, hEm, hE0, hEav⟩ := h A hA
  obtain ⟨S, hSE, hSm, hSae⟩ := hEm.exists_measurable_subset_ae_eq
  refine ⟨S, hSm, ?_, fun x t ht hsub => hEav x t ht (hsub.trans hSE)⟩
  rw [measure_congr hSae]
  exact hE0

theorem main : Hypothesis → Result := by
  intro h
  unfold Result
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
    · simp
    · intro A hA
      simp at hA
  | cons A L ih =>
    intro hL
    obtain ⟨E, hEm, hE0, hEav⟩ := ih (fun B hB => hL B (by simp [hB]))
    obtain ⟨F, hFm, hF0, hFav⟩ := measurable_avoider h (hL A (by simp))
    obtain ⟨y, hy⟩ := exists_shift_inter_pos hEm hFm hE0 hF0
    refine ⟨E ∩ (fun z => z + y) ⁻¹' F, hEm.inter (hFm.preimage (measurable_add_const y)), hy, ?_⟩
    intro B hB x t ht hsub
    rcases List.mem_cons.1 hB with hBA | hB'
    · rw [hBA] at hsub
      exact avoid_preimage_add y hFav x t ht (hsub.trans Set.inter_subset_right)
    · exact hEav B hB' x t ht (hsub.trans Set.inter_subset_left)

theorem reverse : Result → Hypothesis := by
  intro h
  unfold Hypothesis
  intro A hA
  obtain ⟨E, hEm, hE0, hE⟩ := h [A] (by
    intro B hB
    rw [List.mem_singleton] at hB
    rw [hB]
    exact hA)
  exact ⟨E, hEm.nullMeasurableSet, hE0, hE A (by simp)⟩
