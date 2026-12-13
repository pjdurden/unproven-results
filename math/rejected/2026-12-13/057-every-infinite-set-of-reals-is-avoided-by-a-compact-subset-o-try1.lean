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
/-- Every infinite set of reals is avoided, in every affine position, by some compact
subset of `[0,1]` of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Set.Icc (0:ℝ) 1 ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) K ∧
      ∀ x t : ℝ, t ≠ 0 → ∃ a ∈ A, x + t * a ∉ K

-- @@ Proof
open MeasureTheory

theorem main : Hypothesis → Result := by
  intro hH A hA
  obtain ⟨E, hEm, hEpos, hEav⟩ := hH A hA
  obtain ⟨E', hE'sub, hE'm, hE'ae⟩ := hEm.exists_measurable_subset_ae_eq
  have hE'pos : 0 < volume E' := by rw [measure_congr hE'ae]; exact hEpos
  have hex : ∃ n : ℤ, 0 < volume (E' ∩ Set.Ico (n:ℝ) (n+1)) := by
    by_contra hcon
    push_neg at hcon
    have h0 : ∀ n : ℤ, volume (E' ∩ Set.Ico (n:ℝ) (n+1)) = 0 :=
      fun n => nonpos_iff_eq_zero.1 (hcon n)
    have hsub : E' ⊆ ⋃ n : ℤ, E' ∩ Set.Ico (n:ℝ) (n+1) := by
      intro y hy
      exact Set.mem_iUnion.2 ⟨⌊y⌋, hy, Int.floor_le y, Int.lt_floor_add_one y⟩
    have hz : volume E' = 0 := measure_mono_null hsub (measure_iUnion_null h0)
    rw [hz] at hE'pos
    exact lt_irrefl _ hE'pos
  obtain ⟨n, hn⟩ := hex
  have hFm : MeasurableSet (E' ∩ Set.Ico (n:ℝ) (n+1)) := hE'm.inter measurableSet_Ico
  have hFfin : volume (E' ∩ Set.Ico (n:ℝ) (n+1)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  obtain ⟨K, hKF, hKc, hKpos⟩ := hFm.exists_lt_isCompact_of_ne_top hFfin hn
  refine ⟨(fun y => y + (n:ℝ)) ⁻¹' K, ?_, ?_, ?_, ?_⟩
  · exact (Homeomorph.addRight (n:ℝ)).isCompact_preimage.2 hKc
  · intro y hy
    have h1 := (hKF (show y + (n:ℝ) ∈ K from hy)).2
    simp only [Set.mem_Ico] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · rw [measure_preimage_add_right]
    exact hKpos
  · intro x t ht
    by_contra hcon
    push_neg at hcon
    apply hEav (x + n) t ht
    unfold affineCopy
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hz
    have hmem := hKF (show x + t * a + (n:ℝ) ∈ K from hcon a ha)
    apply hE'sub
    show x + (n:ℝ) + t * a ∈ E'
    have h2 : x + t * a + (n:ℝ) = x + n + t * a := by ring
    rw [← h2]
    exact hmem.1

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨K, hKc, _, hKpos, hKav⟩ := hR A hA
  refine ⟨K, hKc.measurableSet.nullMeasurableSet, hKpos, ?_⟩
  intro x t ht hsub
  obtain ⟨a, ha, hna⟩ := hKav x t ht
  exact hna (hsub ⟨a, ha, rfl⟩)
