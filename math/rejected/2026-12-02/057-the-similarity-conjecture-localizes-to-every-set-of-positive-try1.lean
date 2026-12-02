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
/-- Every measurable set of positive measure contains a measurable subset of positive measure
containing no affine copy `x + t A` (`t ≠ 0`) of a given infinite set `A`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ S : Set ℝ, MeasurableSet S →
    0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) S →
    ∃ K : Set ℝ, K ⊆ S ∧ MeasurableSet K ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) K ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ K)

-- @@ Proof
open MeasureTheory

lemma translate_avoid (A E : Set ℝ) (x : ℝ)
    (hE : ∀ c t : ℝ, t ≠ 0 → ¬ (affineCopy c t A ⊆ E)) :
    ∀ c t : ℝ, t ≠ 0 → ¬ (affineCopy c t A ⊆ (fun y => y + x) ⁻¹' E) := by
  intro c t ht hsub
  apply hE (c + x) t ht
  unfold affineCopy at hsub ⊢
  rintro z ⟨a, ha, rfl⟩
  have h1 : c + t * a ∈ (fun y => y + x) ⁻¹' E := hsub (Set.mem_image_of_mem _ ha)
  have h2 : c + x + t * a = c + t * a + x := by ring
  show c + x + t * a ∈ E
  rw [h2]
  exact h1

lemma exists_translate_pos (S E : Set ℝ) (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hSpos : 0 < volume S) (hEpos : 0 < volume E) :
    ∃ x : ℝ, 0 < volume (S ∩ (fun y => y + x) ⁻¹' E) := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      S.indicator (1 : ℝ → ENNReal) p.2 * E.indicator (1 : ℝ → ENNReal) (p.2 + p.1)) := by
    have h1 : Measurable (fun p : ℝ × ℝ => S.indicator (1 : ℝ → ENNReal) p.2) :=
      (measurable_one.indicator hS).comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ => E.indicator (1 : ℝ → ENNReal) (p.2 + p.1)) :=
      (measurable_one.indicator hE).comp (measurable_snd.add measurable_fst)
    exact h1.mul h2
  have hswap : ∫⁻ x, ∫⁻ y, S.indicator (1 : ℝ → ENNReal) y * E.indicator 1 (y + x)
      = ∫⁻ y, ∫⁻ x, S.indicator (1 : ℝ → ENNReal) y * E.indicator 1 (y + x) :=
    lintegral_lintegral_swap hmeas.aemeasurable
  have hinner : ∀ y : ℝ, ∫⁻ x, S.indicator (1 : ℝ → ENNReal) y * E.indicator 1 (y + x)
      = S.indicator (1 : ℝ → ENNReal) y * volume E := by
    intro y
    have hm : Measurable (fun x : ℝ => E.indicator (1 : ℝ → ENNReal) (y + x)) :=
      (measurable_one.indicator hE).comp (measurable_const_add y)
    rw [lintegral_const_mul _ hm]
    rw [lintegral_add_left_eq_self (E.indicator (1 : ℝ → ENNReal)) y]
    rw [lintegral_indicator_one hE]
  have hright : ∫⁻ y, ∫⁻ x, S.indicator (1 : ℝ → ENNReal) y * E.indicator 1 (y + x)
      = volume S * volume E := by
    simp_rw [hinner]
    rw [lintegral_mul_const _ (measurable_one.indicator hS), lintegral_indicator_one hS]
  have hleft : ∀ x : ℝ, ∫⁻ y, S.indicator (1 : ℝ → ENNReal) y * E.indicator 1 (y + x) = 0 := by
    intro x
    refine nonpos_iff_eq_zero.mp ?_
    calc ∫⁻ y, S.indicator (1 : ℝ → ENNReal) y * E.indicator 1 (y + x)
        ≤ ∫⁻ y, (S ∩ (fun y => y + x) ⁻¹' E).indicator (1 : ℝ → ENNReal) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ S <;> by_cases hx : y + x ∈ E <;>
            simp [Set.indicator, hy, hx]
      _ = volume (S ∩ (fun y => y + x) ⁻¹' E) :=
          lintegral_indicator_one (hS.inter (hE.preimage (measurable_add_const x)))
      _ ≤ 0 := hcon x
  have hzero : ∫⁻ x, ∫⁻ y, S.indicator (1 : ℝ → ENNReal) y * E.indicator 1 (y + x) = 0 := by
    simp only [hleft, lintegral_zero]
  have key := hswap
  rw [hzero, hright] at key
  exact (mul_ne_zero hSpos.ne' hEpos.ne') key.symm

theorem main : Hypothesis → Result := by
  intro hH A hA S hS hSpos
  obtain ⟨E₀, hE₀m, hE₀pos, hE₀avoid⟩ := hH A hA
  obtain ⟨E, hEsub, hEm, hEae⟩ := hE₀m.exists_measurable_subset_ae_eq
  have hEpos : 0 < volume E := by
    rw [measure_congr hEae]
    exact hE₀pos
  have hEavoid : ∀ c t : ℝ, t ≠ 0 → ¬ (affineCopy c t A ⊆ E) :=
    fun c t ht h => hE₀avoid c t ht (h.trans hEsub)
  obtain ⟨x, hx⟩ := exists_translate_pos S E hS hEm hSpos hEpos
  refine ⟨S ∩ (fun y => y + x) ⁻¹' E, Set.inter_subset_left,
    hS.inter (hEm.preimage (measurable_add_const x)), hx, ?_⟩
  intro c t ht hsub
  exact translate_avoid A E x hEavoid c t ht (hsub.trans Set.inter_subset_right)

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨K, -, hKm, hKpos, hK⟩ := hR A hA Set.univ MeasurableSet.univ (by simp)
  exact ⟨K, hKm.nullMeasurableSet, hKpos, hK⟩
