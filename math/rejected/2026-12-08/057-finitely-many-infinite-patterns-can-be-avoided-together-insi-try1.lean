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
/-- Inside every measurable set of positive measure, any finite family of infinite sets of reals
can be avoided simultaneously by a single measurable subset of positive measure. -/
def Result : Prop :=
  ∀ F : Set ℝ, MeasurableSet F → 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F →
    ∀ S : Finset (Set ℝ), (∀ A ∈ S, A.Infinite) →
      ∃ E ⊆ F, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
        ∀ A ∈ S, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Proof
open MeasureTheory

theorem exists_translate_inter_pos {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE0 : (volume : Measure ℝ) E ≠ 0) (hF0 : (volume : Measure ℝ) F ≠ 0) :
    ∃ x : ℝ, (volume : Measure ℝ) (F ∩ (fun y => y + x) ⁻¹' E) ≠ 0 := by
  classical
  by_contra hcon
  have hcon' : ∀ x : ℝ, (volume : Measure ℝ) (F ∩ (fun y => y + x) ⁻¹' E) = 0 := by
    intro x
    by_contra h
    exact hcon ⟨x, h⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Set (ℝ × ℝ),
      S = Prod.snd ⁻¹' F ∩ (fun p : ℝ × ℝ => p.2 + p.1) ⁻¹' E := ⟨_, rfl⟩
  have hS : MeasurableSet S := by
    rw [hSdef]
    exact (measurable_snd hF).inter ((measurable_snd.add measurable_fst) hE)
  have hfib : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' S) = 0 := by
    intro x
    have e : Prod.mk x ⁻¹' S = F ∩ (fun y => y + x) ⁻¹' E := by
      ext y
      simp [hSdef]
    rw [e]
    exact hcon' x
  have hfib2 : ∀ y : ℝ, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' S)
      = F.indicator (fun _ => (volume : Measure ℝ) E) y := by
    intro y
    by_cases hy : y ∈ F
    · rw [Set.indicator_apply, if_pos hy]
      have e : (fun x => (x, y)) ⁻¹' S = (fun x => y + x) ⁻¹' E := by
        ext x
        simp [hSdef, hy]
      rw [e, measure_preimage_add]
    · rw [Set.indicator_apply, if_neg hy]
      have e : (fun x => (x, y)) ⁻¹' S = ∅ := by
        ext x
        simp [hSdef, hy]
      rw [e, measure_empty]
  have h1 : ((volume : Measure ℝ).prod (volume : Measure ℝ)) S = 0 := by
    rw [Measure.prod_apply hS]
    exact (lintegral_congr hfib).trans lintegral_zero
  have h2 : ((volume : Measure ℝ).prod (volume : Measure ℝ)) S
      = (volume : Measure ℝ) E * (volume : Measure ℝ) F := by
    rw [Measure.prod_apply_symm hS, ← lintegral_indicator_const hF]
    exact lintegral_congr hfib2
  rw [h2] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact hE0 h
  · exact hF0 h

theorem exists_subset_avoiding (hH : Hypothesis) {A : Set ℝ} (hA : A.Infinite)
    {F : Set ℝ} (hF : MeasurableSet F) (hF0 : 0 < (volume : Measure ℝ) F) :
    ∃ E ⊆ F, MeasurableSet E ∧ 0 < (volume : Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E) := by
  obtain ⟨E', hnm, hpos, havoid⟩ := hH A hA
  obtain ⟨E'', hsub, hm, hae⟩ := hnm.exists_measurable_subset_ae_eq
  have hE''0 : (volume : Measure ℝ) E'' ≠ 0 := by
    rw [measure_congr hae]
    exact hpos.ne'
  obtain ⟨x, hx⟩ := exists_translate_inter_pos hm hF hE''0 hF0.ne'
  refine ⟨F ∩ (fun y => y + x) ⁻¹' E'', fun _ h => h.1,
    hF.inter ((measurable_id.add_const x) hm), pos_iff_ne_zero.mpr hx, ?_⟩
  intro x' t ht hsub'
  refine havoid (x' + x) t ht ?_
  intro y hy
  obtain ⟨a, ha, rfl⟩ := (show y ∈ (fun a : ℝ => x' + x + t * a) '' A from hy)
  have hmem : x' + t * a ∈ affineCopy x' t A :=
    Set.mem_image_of_mem (fun a : ℝ => x' + t * a) ha
  have h1 := hsub' hmem
  have h2 : x' + t * a + x ∈ E'' := h1.2
  have e : x' + x + t * a = x' + t * a + x := by ring
  show x' + x + t * a ∈ E'
  rw [e]
  exact hsub h2

theorem main : Hypothesis → Result := by
  intro hH F hF hF0 S
  classical
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨F, fun _ h => h, hF, hF0, fun A hA => by simp at hA⟩
  · intro A s _ ih hall
    obtain ⟨E0, hE0F, hE0m, hE0pos, hE0av⟩ :=
      ih (fun B hB => hall B (Finset.mem_insert_of_mem hB))
    obtain ⟨E1, hE1E0, hE1m, hE1pos, hE1av⟩ :=
      exists_subset_avoiding hH (hall A (Finset.mem_insert_self A s)) hE0m hE0pos
    refine ⟨E1, hE1E0.trans hE0F, hE1m, hE1pos, ?_⟩
    intro B hB x t ht hsub
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hE1av x t ht hsub
    · exact hE0av B hB' x t ht (hsub.trans hE1E0)

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨E, -, hEm, hEpos, hav⟩ :=
    hR Set.univ MeasurableSet.univ (by simp) ({A} : Finset (Set ℝ)) (by simpa using hA)
  exact ⟨E, hEm.nullMeasurableSet, hEpos, hav A (Finset.mem_singleton_self A)⟩
