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
/-- The image of a planar set `A` under the axis-parallel affine map
`(a₁, a₂) ↦ (x₁ + s a₁, x₂ + t a₂)`. -/
def axisAffineCopy (x₁ x₂ s t : ℝ) (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (x₁ + s * p.1, x₂ + t * p.2)) '' A

/-- Planar Erdős similarity statement for axis-parallel affine copies: every infinite planar
set is avoided by some Borel set of positive area. -/
def Result : Prop :=
  ∀ A : Set (ℝ × ℝ), A.Infinite →
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) E ∧
      ∀ x₁ x₂ s t : ℝ, s ≠ 0 → t ≠ 0 → ¬ (axisAffineCopy x₁ x₂ s t A ⊆ E)

-- @@ Proof
open MeasureTheory

lemma proj_infinite {A : Set (ℝ × ℝ)} (hA : A.Infinite) :
    (Prod.fst '' A).Infinite ∨ (Prod.snd '' A).Infinite := by
  rcases Classical.em (Prod.fst '' A).Infinite with h1 | h1
  · exact Or.inl h1
  rcases Classical.em (Prod.snd '' A).Infinite with h2 | h2
  · exact Or.inr h2
  exfalso
  have f1 : (Prod.fst '' A).Finite := Set.not_infinite.mp h1
  have f2 : (Prod.snd '' A).Finite := Set.not_infinite.mp h2
  have hsub : A ⊆ (Prod.fst '' A) ×ˢ (Prod.snd '' A) := fun p hp =>
    Set.mem_prod.2 ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  have hfin : ((Prod.fst '' A) ×ˢ (Prod.snd '' A)).Finite := by
    first
    | exact f1.prod f2
    | exact Set.Finite.prod f1 f2
  exact hA (hfin.subset hsub)

lemma measurable_core {E : Set ℝ} (hE : NullMeasurableSet E (volume : Measure ℝ)) :
    ∃ F : Set ℝ, F ⊆ E ∧ MeasurableSet F ∧ volume F = volume E := by
  obtain ⟨F, hFE, hFm, hFae⟩ := hE.exists_measurable_subset_ae_eq
  exact ⟨F, hFE, hFm, measure_congr hFae⟩

lemma vol_prod (u v : Set ℝ) :
    (volume : Measure (ℝ × ℝ)) (u ×ˢ v) = volume u * volume v := by
  first
  | rw [Measure.volume_eq_prod, Measure.prod_prod]
  | exact Measure.prod_prod u v

lemma icc_ne : (volume : Measure ℝ) (Set.Icc (0:ℝ) 1) ≠ 0 := by
  rw [Real.volume_Icc]
  first
  | norm_num
  | simp

lemma mul_ne {a b : ENNReal} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < a * b := by
  first
  | exact ENNReal.mul_pos ha hb
  | exact pos_iff_ne_zero.2 (mul_ne_zero ha hb)

theorem main : Hypothesis → Result := by
  intro hH A hA
  rcases proj_infinite hA with h1 | h2
  · obtain ⟨E, hEm, hEpos, hEav⟩ := hH _ h1
    obtain ⟨F, hFE, hFm, hFvol⟩ := measurable_core hEm
    have hF0 : (volume : Measure ℝ) F ≠ 0 := by rw [hFvol]; exact hEpos.ne'
    refine ⟨F ×ˢ Set.Icc (0:ℝ) 1, hFm.prod measurableSet_Icc, ?_, ?_⟩
    · rw [vol_prod]
      exact mul_ne hF0 icc_ne
    · intro x₁ x₂ s t hs _ht hsub
      apply hEav x₁ s hs
      intro y hy
      change y ∈ (fun a : ℝ => x₁ + s * a) '' (Prod.fst '' A) at hy
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨p, hp, rfl⟩ := ha
      have hmem : ((x₁ + s * p.1, x₂ + t * p.2) : ℝ × ℝ) ∈ F ×ˢ Set.Icc (0:ℝ) 1 :=
        hsub ⟨p, hp, rfl⟩
      exact hFE (Set.mem_prod.1 hmem).1
  · obtain ⟨E, hEm, hEpos, hEav⟩ := hH _ h2
    obtain ⟨F, hFE, hFm, hFvol⟩ := measurable_core hEm
    have hF0 : (volume : Measure ℝ) F ≠ 0 := by rw [hFvol]; exact hEpos.ne'
    refine ⟨Set.Icc (0:ℝ) 1 ×ˢ F, measurableSet_Icc.prod hFm, ?_, ?_⟩
    · rw [vol_prod]
      exact mul_ne icc_ne hF0
    · intro x₁ x₂ s t _hs ht hsub
      apply hEav x₂ t ht
      intro y hy
      change y ∈ (fun a : ℝ => x₂ + t * a) '' (Prod.snd '' A) at hy
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨p, hp, rfl⟩ := ha
      have hmem : ((x₁ + s * p.1, x₂ + t * p.2) : ℝ × ℝ) ∈ Set.Icc (0:ℝ) 1 ×ˢ F :=
        hsub ⟨p, hp, rfl⟩
      exact hFE (Set.mem_prod.1 hmem).2
