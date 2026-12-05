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
/-- For every infinite `A ⊆ ℝ` there is a planar set of positive area containing no
collinear similar copy `{p + a • v : a ∈ A}` of `A`, for any point `p` and nonzero `v`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ E : Set (ℝ × ℝ),
      MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) E ∧
      ∀ p v : ℝ × ℝ, v ≠ 0 → ¬ ((fun a : ℝ => p + a • v) '' A ⊆ E)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hyp A hA
  obtain ⟨E, hEm, hEpos, hE⟩ := hyp A hA
  refine ⟨E ×ˢ E, ?_, ?_, ?_⟩
  · rw [MeasureTheory.Measure.volume_eq_prod]
    exact hEm.prod hEm
  · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hEpos.ne' hEpos.ne')
  · intro p v hv H
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := by
        intro hv2
        apply hv
        ext <;> simp [hv1, hv2]
      apply hE p.2 v.2 hv2
      rintro _ ⟨a, ha, rfl⟩
      have h := (Set.mem_prod.mp (H (Set.mem_image_of_mem _ ha))).2
      have e : (p + a • v).2 = p.2 + v.2 * a := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
      show p.2 + v.2 * a ∈ E
      rw [← e]
      exact h
    · apply hE p.1 v.1 hv1
      rintro _ ⟨a, ha, rfl⟩
      have h := (Set.mem_prod.mp (H (Set.mem_image_of_mem _ ha))).1
      have e : (p + a • v).1 = p.1 + v.1 * a := by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      show p.1 + v.1 * a ∈ E
      rw [← e]
      exact h
