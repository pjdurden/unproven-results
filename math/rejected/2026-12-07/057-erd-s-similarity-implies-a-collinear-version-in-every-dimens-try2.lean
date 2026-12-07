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
/-- In every dimension `n`, for every infinite `A ⊆ ℝ` there is a measurable set of positive
volume in `ℝⁿ` containing no collinear copy `{p + a • v : a ∈ A}` with `v ≠ 0`. -/
def Result : Prop :=
  ∀ n : ℕ, ∀ A : Set ℝ, A.Infinite →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) E ∧
      ∀ p v : Fin n → ℝ, v ≠ 0 → ¬ (∀ a ∈ A, p + a • v ∈ E)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h n A hA
  obtain ⟨E, hEm, hEpos, hEav⟩ := h A hA
  obtain ⟨F, hFE, hFm, hFae⟩ := hEm.exists_measurable_subset_ae_eq
  have hF : 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F := by
    rwa [MeasureTheory.measure_congr hFae]
  refine ⟨Set.univ.pi (fun _ : Fin n => F), MeasurableSet.univ_pi (fun _ => hFm), ?_, ?_⟩
  · rw [MeasureTheory.volume_pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hF.ne')
  · intro p v hv hsub
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc
      exact hv (funext fun j => by_contra fun hj => hc ⟨j, hj⟩)
    apply hEav (p i) (v i) hi
    rintro _ ⟨a, ha, rfl⟩
    apply hFE
    have hmem := (Set.mem_univ_pi.mp (hsub a ha)) i
    have e : (p + a • v) i = p i + v i * a := by
      simp [mul_comm]
    show p i + v i * a ∈ F
    rw [← e]
    exact hmem
