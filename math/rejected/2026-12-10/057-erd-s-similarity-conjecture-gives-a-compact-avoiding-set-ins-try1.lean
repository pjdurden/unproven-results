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
  ∀ A : Set ℝ, A.Infinite →
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Set.Icc (0:ℝ) 1 ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) K ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ K)

-- @@ Proof
open MeasureTheory

lemma exists_pos_slab {F : Set ℝ} (hF : 0 < (volume : Measure ℝ) F) :
    ∃ n : ℤ, 0 < (volume : Measure ℝ) (F ∩ Set.Ico (n:ℝ) (n+1)) := by
  by_contra h
  push_neg at h
  have hcover : F = ⋃ n : ℤ, F ∩ Set.Ico (n:ℝ) (n+1) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · intro hy
      exact ⟨⌊y⌋, hy, Int.floor_le y, Int.lt_floor_add_one y⟩
    · rintro ⟨n, hy, -⟩
      exact hy
  have h0 : (volume : Measure ℝ) F = 0 := by
    rw [hcover]
    exact measure_iUnion_null (fun n => nonpos_iff_eq_zero.mp (h n))
  rw [h0] at hF
  exact lt_irrefl _ hF

theorem main : Hypothesis → Result := by
  intro hH A hA
  obtain ⟨E, hEm, hEpos, hEavoid⟩ := hH A hA
  obtain ⟨F, hFE, hFm, hFae⟩ := hEm.exists_measurable_subset_ae_eq
  have hFpos : 0 < (volume : Measure ℝ) F := by
    rw [measure_congr hFae]; exact hEpos
  obtain ⟨n, hn⟩ := exists_pos_slab hFpos
  have hGm : MeasurableSet ((fun y : ℝ => y + (n:ℝ)) ⁻¹' (F ∩ Set.Ico (n:ℝ) (n+1))) :=
    (hFm.inter measurableSet_Ico).preimage (measurable_add_const _)
  have hGvol : (volume : Measure ℝ) ((fun y : ℝ => y + (n:ℝ)) ⁻¹' (F ∩ Set.Ico (n:ℝ) (n+1)))
      = (volume : Measure ℝ) (F ∩ Set.Ico (n:ℝ) (n+1)) :=
    measure_preimage_add_right volume (n:ℝ) _
  have hGsub : (fun y : ℝ => y + (n:ℝ)) ⁻¹' (F ∩ Set.Ico (n:ℝ) (n+1)) ⊆ Set.Icc (0:ℝ) 1 := by
    intro y hy
    rw [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico] at hy
    exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hGfin : (volume : Measure ℝ) ((fun y : ℝ => y + (n:ℝ)) ⁻¹' (F ∩ Set.Ico (n:ℝ) (n+1)))
      ≠ ⊤ :=
    ((measure_mono hGsub).trans_lt measure_Icc_lt_top).ne
  have hGpos : 0 < (volume : Measure ℝ)
      ((fun y : ℝ => y + (n:ℝ)) ⁻¹' (F ∩ Set.Ico (n:ℝ) (n+1))) := by
    rw [hGvol]; exact hn
  obtain ⟨K, hKG, hKc, hKpos⟩ := hGm.exists_lt_isCompact_of_ne_top hGfin hGpos
  refine ⟨K, hKc, hKG.trans hGsub, hKpos, ?_⟩
  intro x t ht hsub
  apply hEavoid (x + n) t ht
  unfold affineCopy at hsub ⊢
  rintro _ ⟨a, ha, rfl⟩
  show x + (n:ℝ) + t * a ∈ E
  have hmem : x + t * a ∈ K := hsub (Set.mem_image_of_mem _ ha)
  have hG' := hKG hmem
  rw [Set.mem_preimage, Set.mem_inter_iff] at hG'
  have h3 : x + (n:ℝ) + t * a = x + t * a + (n:ℝ) := by ring
  rw [h3]
  exact hFE hG'.1
