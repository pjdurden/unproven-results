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
/-- For every infinite set `A` of reals there is a compact set of positive Lebesgue measure
containing no affine copy `x + t A` with `t ≠ 0`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ K : Set ℝ, IsCompact K ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) K ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ K)

-- @@ Proof
open MeasureTheory

lemma exists_bounded_pos (F : Set ℝ) (hF : 0 < (volume : Measure ℝ) F) :
    ∃ n : ℕ, 0 < (volume : Measure ℝ) (F ∩ Set.Icc (-(n:ℝ)) n) := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have hcover : F = ⋃ n : ℕ, F ∩ Set.Icc (-(n:ℝ)) n := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge |y|
      exact ⟨n, hy, by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    · rintro ⟨n, hy, _⟩
      exact hy
  have h0 : (volume : Measure ℝ) (⋃ n : ℕ, F ∩ Set.Icc (-(n:ℝ)) n) = 0 :=
    measure_iUnion_null (fun n => nonpos_iff_eq_zero.mp (h n))
  rw [← hcover] at h0
  exact (ne_of_gt hF) h0

theorem main : Hypothesis → Result := by
  intro hH A hA
  obtain ⟨E, hEm, hEpos, hE⟩ := hH A hA
  obtain ⟨F, hFE, hFm, hFae⟩ := hEm.exists_measurable_subset_ae_eq
  have hFpos : 0 < (volume : Measure ℝ) F := by
    rw [measure_congr hFae]; exact hEpos
  obtain ⟨n, hn⟩ := exists_bounded_pos F hFpos
  have hGm : MeasurableSet (F ∩ Set.Icc (-(n:ℝ)) n) := hFm.inter measurableSet_Icc
  have hIcc : (volume : Measure ℝ) (Set.Icc (-(n:ℝ)) n) ≠ ⊤ := measure_Icc_lt_top.ne
  have hGfin : (volume : Measure ℝ) (F ∩ Set.Icc (-(n:ℝ)) n) ≠ ⊤ :=
    ne_top_of_le_ne_top hIcc (measure_mono Set.inter_subset_right)
  obtain ⟨K, hKG, hKc, hKpos⟩ : ∃ K ⊆ F ∩ Set.Icc (-(n:ℝ)) n,
      IsCompact K ∧ 0 < (volume : Measure ℝ) K :=
    hGm.exists_lt_isCompact_of_ne_top hGfin hn
  refine ⟨K, hKc, hKpos, ?_⟩
  intro x t ht hsub
  exact hE x t ht (fun y hy => hFE (hKG (hsub hy)).1)

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨K, hKc, hKpos, hK⟩ := hR A hA
  exact ⟨K, hKc.isClosed.measurableSet.nullMeasurableSet, hKpos, hK⟩
