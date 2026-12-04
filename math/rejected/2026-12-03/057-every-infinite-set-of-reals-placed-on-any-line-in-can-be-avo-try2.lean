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
/-- The image of `A ⊆ ℝ` placed on the line through `p` with direction `v` in `ℝⁿ`. -/
def lineCopy {n : ℕ} (p v : Fin n → ℝ) (A : Set ℝ) : Set (Fin n → ℝ) :=
  (fun a : ℝ => p + a • v) '' A

/-- In every dimension `n`, every infinite set of reals is avoided, along every line and at
every nonzero scale, by some Borel set of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ n : ℕ, ∀ A : Set ℝ, A.Infinite →
    ∃ F : Set (Fin n → ℝ), MeasurableSet F ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) F ∧
      ∀ p v : Fin n → ℝ, v ≠ 0 → ¬ (lineCopy p v A ⊆ F)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH n A hA
  obtain ⟨E, hEm, hEpos, hE⟩ := hH A hA
  obtain ⟨T, hTE, hTm, hTae⟩ := hEm.exists_measurable_subset_ae_eq
  have hTpos : 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) T := by
    rw [MeasureTheory.measure_congr hTae]
    exact hEpos
  refine ⟨Set.univ.pi (fun _ : Fin n => T), MeasurableSet.univ_pi (fun _ => hTm), ?_, ?_⟩
  · rw [MeasureTheory.volume_pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt hTpos)
  · intro p v hv hsub
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hi' : v i ≠ 0 := hi
    apply hE (p i) (v i) hi'
    intro y hy
    unfold affineCopy at hy
    obtain ⟨a, ha, rfl⟩ := hy
    show p i + v i * a ∈ E
    have hmem : p + a • v ∈ Set.univ.pi (fun _ : Fin n => T) :=
      hsub (Set.mem_image_of_mem (fun a : ℝ => p + a • v) ha)
    have hcoord : (p + a • v) i ∈ T := (Set.mem_univ_pi.mp hmem) i
    have h2 : (p + a • v) i = p i + v i * a := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h2] at hcoord
    exact hTE hcoord
