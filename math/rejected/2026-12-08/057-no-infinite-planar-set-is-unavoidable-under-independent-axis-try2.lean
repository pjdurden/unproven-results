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
/-- Copy of a planar set under translation by `(x, y)` and independent axis scalings `a`, `d`. -/
def planarCopy (x y a d : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (x + a * p.1, y + d * p.2)) '' S

/-- Copy of a planar set after swapping the axes, then scaling and translating. -/
def swappedCopy (x y a d : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (x + a * p.2, y + d * p.1)) '' S

/-- Every infinite planar set is avoided by some measurable set of positive area, simultaneously
for all copies under translations, independent nonzero axis scalings, and axis swaps. -/
def Result : Prop :=
  ∀ S : Set (ℝ × ℝ), S.Infinite →
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) E ∧
      ∀ x y a d : ℝ, a ≠ 0 → d ≠ 0 →
        ¬ (planarCopy x y a d S ⊆ E) ∧ ¬ (swappedCopy x y a d S ⊆ E)

-- @@ Proof
lemma avoid_measurable (h : Hypothesis) (B : Set ℝ) (hB : B.Infinite) :
    ∃ F : Set ℝ, MeasurableSet F ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t B ⊆ F) := by
  obtain ⟨E, hE, hpos, havoid⟩ := h B hB
  obtain ⟨F, hFE, hFm, hae⟩ := hE.exists_measurable_subset_ae_eq
  refine ⟨F, hFm, ?_, fun x t ht hsub => havoid x t ht (hsub.trans hFE)⟩
  rw [MeasureTheory.measure_congr hae]
  exact hpos

lemma prod_pos_vol (F : Set ℝ) (hpos : 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F) :
    0 < (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) (F ×ˢ F) := by
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  exact ENNReal.mul_pos hpos.ne' hpos.ne'

theorem main : Hypothesis → Result := by
  intro h S hS
  have hcases : (Prod.fst '' S).Infinite ∨ (Prod.snd '' S).Infinite := by
    by_contra hc
    rw [not_or, Set.not_infinite, Set.not_infinite] at hc
    exact hS ((hc.1.prod hc.2).subset fun p hp =>
      Set.mem_prod.2 ⟨Set.mem_image_of_mem _ hp, Set.mem_image_of_mem _ hp⟩)
  rcases hcases with h1 | h2
  · obtain ⟨F, hFm, hpos, hF⟩ := avoid_measurable h _ h1
    refine ⟨F ×ˢ F, hFm.prod hFm, prod_pos_vol F hpos, ?_⟩
    intro x y a d ha hd
    refine ⟨fun hsub => hF x a ha ?_, fun hsub => hF y d hd ?_⟩
    · intro z hz
      unfold affineCopy at hz
      rcases hz with ⟨b, ⟨p, hp, rfl⟩, rfl⟩
      have hm : (x + a * p.1, y + d * p.2) ∈ F ×ˢ F :=
        hsub (Set.mem_image_of_mem (fun q : ℝ × ℝ => (x + a * q.1, y + d * q.2)) hp)
      exact (Set.mem_prod.1 hm).1
    · intro z hz
      unfold affineCopy at hz
      rcases hz with ⟨b, ⟨p, hp, rfl⟩, rfl⟩
      have hm : (x + a * p.2, y + d * p.1) ∈ F ×ˢ F :=
        hsub (Set.mem_image_of_mem (fun q : ℝ × ℝ => (x + a * q.2, y + d * q.1)) hp)
      exact (Set.mem_prod.1 hm).2
  · obtain ⟨F, hFm, hpos, hF⟩ := avoid_measurable h _ h2
    refine ⟨F ×ˢ F, hFm.prod hFm, prod_pos_vol F hpos, ?_⟩
    intro x y a d ha hd
    refine ⟨fun hsub => hF y d hd ?_, fun hsub => hF x a ha ?_⟩
    · intro z hz
      unfold affineCopy at hz
      rcases hz with ⟨b, ⟨p, hp, rfl⟩, rfl⟩
      have hm : (x + a * p.1, y + d * p.2) ∈ F ×ˢ F :=
        hsub (Set.mem_image_of_mem (fun q : ℝ × ℝ => (x + a * q.1, y + d * q.2)) hp)
      exact (Set.mem_prod.1 hm).2
    · intro z hz
      unfold affineCopy at hz
      rcases hz with ⟨b, ⟨p, hp, rfl⟩, rfl⟩
      have hm : (x + a * p.2, y + d * p.1) ∈ F ×ˢ F :=
        hsub (Set.mem_image_of_mem (fun q : ℝ × ℝ => (x + a * q.2, y + d * q.1)) hp)
      exact (Set.mem_prod.1 hm).1
