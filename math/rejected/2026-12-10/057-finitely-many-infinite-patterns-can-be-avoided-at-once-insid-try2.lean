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
/-- Finitely many infinite patterns can be avoided simultaneously by a positive-measure
subset of any given set of positive measure. -/
def Result : Prop :=
  ∀ S : Finset (Set ℝ), (∀ A ∈ S, A.Infinite) →
    ∀ F : Set ℝ, MeasurableSet F → 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F →
      ∃ E ⊆ F, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
        ∀ A ∈ S, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Proof
open MeasureTheory

lemma avoid_mono {A E E' : Set ℝ} (h : E' ⊆ E)
    (hE : ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)) :
    ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E') :=
  fun x t ht hc => hE x t ht (hc.trans h)

lemma avoid_shift {A E0 : Set ℝ} (y : ℝ)
    (hE : ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E0)) :
    ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ {z | z + y ∈ E0}) := by
  intro x t ht hc
  apply hE (x + y) t ht
  intro z hz
  unfold affineCopy at hz hc
  obtain ⟨a, ha, rfl⟩ := hz
  have hmem : x + t * a ∈ {z | z + y ∈ E0} := hc ⟨a, ha, rfl⟩
  simp only [Set.mem_setOf_eq] at hmem
  have e : x + y + t * a = x + t * a + y := by ring
  show x + y + t * a ∈ E0
  rw [e]
  exact hmem

lemma exists_pos_slice {E0 F : Set ℝ} (hE0 : MeasurableSet E0) (hF : MeasurableSet F)
    (h0 : 0 < (volume : Measure ℝ) E0) (hF0 : 0 < (volume : Measure ℝ) F) :
    ∃ y : ℝ, 0 < (volume : Measure ℝ) {x | x ∈ F ∧ x + y ∈ E0} := by
  classical
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ F ∧ p.1 + p.2 ∈ E0} with hS
  have hSm : MeasurableSet S := by
    rw [hS]
    first
      | exact (measurable_fst hF).inter ((measurable_fst.add measurable_snd) hE0)
      | measurability
  have h1 : (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)) S
      = (volume : Measure ℝ) E0 * (volume : Measure ℝ) F := by
    rw [Measure.prod_apply hSm]
    have key : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' S)
        = F.indicator (fun _ => (volume : Measure ℝ) E0) x := by
      intro x
      by_cases hx : x ∈ F
      · rw [Set.indicator_apply, if_pos hx]
        have e : Prod.mk x ⁻¹' S = (fun h => x + h) ⁻¹' E0 := by
          ext y; simp [hS, hx]
        rw [e]
        first
          | exact measure_preimage_add (volume : Measure ℝ) x E0
          | exact measure_preimage_add (μ := (volume : Measure ℝ)) x E0
          | simp
      · rw [Set.indicator_apply, if_neg hx]
        have e : Prod.mk x ⁻¹' S = ∅ := by
          ext y; simp [hS, hx]
        rw [e, measure_empty]
    simp_rw [key]
    first
      | exact lintegral_indicator_const hF _
      | simp [lintegral_indicator_const hF]
  have hpos : (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)) S ≠ 0 := by
    rw [h1]; exact mul_ne_zero h0.ne' hF0.ne'
  by_contra hcon
  push_neg at hcon
  have hzero : ∀ y : ℝ, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' S) = 0 := by
    intro y
    have e : (fun x => (x, y)) ⁻¹' S = {x | x ∈ F ∧ x + y ∈ E0} := by
      ext x; simp [hS]
    rw [e]
    first
      | exact nonpos_iff_eq_zero.mp (hcon y)
      | exact le_antisymm (hcon y) bot_le
      | exact le_antisymm (hcon y) zero_le
  apply hpos
  rw [Measure.prod_apply_symm hSm]
  simp [hzero]

lemma hereditary (hH : Hypothesis) {A F : Set ℝ} (hA : A.Infinite)
    (hF : NullMeasurableSet F (volume : Measure ℝ)) (hF0 : 0 < (volume : Measure ℝ) F) :
    ∃ E ⊆ F, MeasurableSet E ∧ 0 < (volume : Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E) := by
  obtain ⟨E0, hE0m, hE0pos, hE0av⟩ := hH A hA
  obtain ⟨E1, hE1sub, hE1m, hE1eq⟩ := hE0m.exists_measurable_subset_ae_eq
  obtain ⟨F1, hF1sub, hF1m, hF1eq⟩ := hF.exists_measurable_subset_ae_eq
  have hE1pos : 0 < (volume : Measure ℝ) E1 := by rw [measure_congr hE1eq]; exact hE0pos
  have hF1pos : 0 < (volume : Measure ℝ) F1 := by rw [measure_congr hF1eq]; exact hF0
  obtain ⟨y, hy⟩ := exists_pos_slice hE1m hF1m hE1pos hF1pos
  refine ⟨{x | x ∈ F1 ∧ x + y ∈ E1}, ?_, ?_, hy, ?_⟩
  · intro x hx; exact hF1sub hx.1
  · exact hF1m.inter ((measurable_id.add_const y) hE1m)
  · have h1 := avoid_shift y (avoid_mono hE1sub hE0av)
    exact avoid_mono (fun x hx => hx.2) h1

theorem main : Hypothesis → Result := by
  intro hH S
  classical
  refine Finset.induction_on S ?_ ?_
  · intro _ F hF hF0
    exact ⟨F, subset_rfl, hF, hF0, fun A hA => by simp at hA⟩
  · intro a s ha ih hS F hF hF0
    obtain ⟨E1, hE1F, hE1m, hE1pos, hE1av⟩ :=
      ih (fun A hA => hS A (Finset.mem_insert_of_mem hA)) F hF hF0
    obtain ⟨E, hEE1, hEm, hEpos, hEav⟩ :=
      hereditary hH (hS a (Finset.mem_insert_self a s)) hE1m.nullMeasurableSet hE1pos
    refine ⟨E, hEE1.trans hE1F, hEm, hEpos, ?_⟩
    intro A hA
    rcases Finset.mem_insert.mp hA with h | h
    · subst h; exact hEav
    · exact avoid_mono hEE1 (hE1av A h)

theorem reverse : Result → Hypothesis := by
  intro hR A hA
  obtain ⟨E, -, hEm, hEpos, hEav⟩ :=
    hR {A} (by simpa using hA) Set.univ MeasurableSet.univ (by simp)
  exact ⟨E, hEm.nullMeasurableSet, hEpos, hEav A (Finset.mem_singleton_self A)⟩
