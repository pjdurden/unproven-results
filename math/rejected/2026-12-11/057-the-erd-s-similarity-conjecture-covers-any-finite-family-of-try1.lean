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
/-- Simultaneous form: any finite family of infinite sets is avoided, in all its affine copies,
by a single measurable set of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ S : Finset (Set ℝ), (∀ A ∈ S, A.Infinite) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ A ∈ S, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Proof
open MeasureTheory

lemma exists_shift_pos {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE0 : 0 < (volume : Measure ℝ) E) (hF0 : 0 < (volume : Measure ℝ) F) :
    ∃ s : ℝ, 0 < (volume : Measure ℝ) (E ∩ (fun y => y + s) ⁻¹' F) := by
  classical
  obtain ⟨P, hPdef⟩ : ∃ P : Set (ℝ × ℝ),
      P = Prod.fst ⁻¹' E ∩ (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' F := ⟨_, rfl⟩
  have hP : MeasurableSet P := by
    rw [hPdef]
    exact (measurable_fst hE).inter ((measurable_fst.add measurable_snd) hF)
  have h1 : ((volume : Measure ℝ).prod (volume : Measure ℝ)) P
      = (volume : Measure ℝ) F * (volume : Measure ℝ) E := by
    rw [Measure.prod_apply hP]
    have key : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' P)
        = E.indicator (fun _ => (volume : Measure ℝ) F) x := by
      intro x
      by_cases hx : x ∈ E
      · rw [Set.indicator_apply, if_pos hx]
        have hset : Prod.mk x ⁻¹' P = (fun s => x + s) ⁻¹' F := by
          ext s
          simp [hPdef, hx]
        rw [hset, measure_preimage_add]
      · rw [Set.indicator_apply, if_neg hx]
        have hset : Prod.mk x ⁻¹' P = ∅ := by
          ext s
          simp [hPdef, hx]
        rw [hset, measure_empty]
    rw [lintegral_congr key, lintegral_indicator_const hE]
  have h2 : ((volume : Measure ℝ).prod (volume : Measure ℝ)) P
      = ∫⁻ s, (volume : Measure ℝ) (E ∩ (fun y => y + s) ⁻¹' F) := by
    rw [Measure.prod_apply_symm hP]
    refine lintegral_congr (fun s => ?_)
    congr 1
    ext x
    simp [hPdef]
  by_contra hcon
  have h0 : ∀ s, (volume : Measure ℝ) (E ∩ (fun y => y + s) ⁻¹' F) = 0 :=
    fun s => nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hcon ⟨s, h⟩))
  have hz : ((volume : Measure ℝ).prod (volume : Measure ℝ)) P = 0 := by
    rw [h2]
    simp [h0]
  rw [h1] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact hF0.ne' h
  · exact hE0.ne' h

lemma avoid_shift {A E : Set ℝ} (h : ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)) (s : ℝ) :
    ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ (fun y => y + s) ⁻¹' E) := by
  intro x t ht hsub
  apply h (x + s) t ht
  intro y hy
  obtain ⟨a, ha, rfl⟩ := hy
  have hm := @hsub (x + t * a) ⟨a, ha, rfl⟩
  simp only [Set.mem_preimage] at hm
  show x + s + t * a ∈ E
  have e : x + s + t * a = x + t * a + s := by ring
  rw [e]
  exact hm

theorem main : Hypothesis → Result := by
  classical
  intro hyp S
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨Set.univ, MeasurableSet.univ, by simp, by simp⟩
  · intro A S _ ih hS
    obtain ⟨E1, hE1m, hE1p, hE1⟩ :=
      ih (fun B hB => hS B (Finset.mem_insert_of_mem hB))
    obtain ⟨E2, hE2n, hE2p, hE2⟩ := hyp A (hS A (Finset.mem_insert_self A S))
    obtain ⟨E3, hE3sub, hE3m, hE3ae⟩ := hE2n.exists_measurable_subset_ae_eq
    have hE3p : 0 < (volume : Measure ℝ) E3 := by
      rw [measure_congr hE3ae]
      exact hE2p
    obtain ⟨s, hs⟩ := exists_shift_pos hE1m hE3m hE1p hE3p
    refine ⟨E1 ∩ (fun y => y + s) ⁻¹' E3,
      hE1m.inter (hE3m.preimage (measurable_id.add_const s)), hs, ?_⟩
    intro B hB x t ht hsub
    rcases Finset.mem_insert.mp hB with hBA | hB
    · subst hBA
      exact avoid_shift (fun x t ht h => hE2 x t ht (h.trans hE3sub)) s x t ht
        (hsub.trans (fun _ h => h.2))
    · exact hE1 B hB x t ht (hsub.trans (fun _ h => h.1))

theorem reverse : Result → Hypothesis := by
  intro h A hA
  obtain ⟨E, hEm, hEp, hE⟩ :=
    h {A} (fun B hB => by rw [Finset.mem_singleton.mp hB]; exact hA)
  exact ⟨E, hEm.nullMeasurableSet, hEp, hE A (Finset.mem_singleton_self A)⟩
