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
/-- Localized Erdos similarity: inside every nondegenerate interval there is a measurable set
of positive measure containing no affine copy of a given infinite set. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ a b : ℝ, a < b →
    ∃ E ⊆ Set.Icc a b,
      MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)

-- @@ Proof
open MeasureTheory

theorem main : Hypothesis → Result := by
  intro H A hA a b hab
  obtain ⟨E0, hE0m, hE0pos, hE0av⟩ := H A hA
  obtain ⟨E, hEsub, hEm, hEae⟩ := hE0m.exists_measurable_subset_ae_eq
  have hpos : 0 < (volume : Measure ℝ) E := by
    rw [measure_congr hEae]; exact hE0pos
  have hav : ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E) :=
    fun x t ht h => hE0av x t ht (h.trans hEsub)
  have hcover : E ⊆ ⋃ n : ℤ, E ∩ Set.Icc (n : ℝ) (n + 1) := fun x hx =>
    Set.mem_iUnion.2 ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 0 < (volume : Measure ℝ) (E ∩ Set.Icc (n : ℝ) (n + 1)) := by
    by_contra h
    push_neg at h
    have h0 : (volume : Measure ℝ) (⋃ n : ℤ, E ∩ Set.Icc (n : ℝ) (n + 1)) = 0 :=
      measure_iUnion_null (fun n => nonpos_iff_eq_zero.1 (h n))
    exact absurd (measure_mono_null hcover h0) hpos.ne'
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = b - a := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; exact sub_pos.2 hab
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = a - s * n := ⟨_, rfl⟩
  refine ⟨{z : ℝ | s⁻¹ * (z + -c) ∈ E ∩ Set.Icc (n : ℝ) (n + 1)}, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨-, hy1, hy2⟩ := hz
    have hsy : s * (s⁻¹ * (z + -c)) = z + -c := mul_inv_cancel_left₀ hs.ne' _
    have h1 := mul_le_mul_of_nonneg_left hy1 hs.le
    have h2 := mul_le_mul_of_nonneg_left hy2 hs.le
    rw [hsy] at h1 h2
    rw [mul_add, mul_one] at h2
    constructor <;> linarith
  · have hmeas : MeasurableSet ((fun z : ℝ => s⁻¹ * (z + -c)) ⁻¹'
        (E ∩ Set.Icc (n : ℝ) (n + 1))) :=
      (hEm.inter measurableSet_Icc).preimage (by fun_prop)
    exact hmeas.nullMeasurableSet
  · show 0 < (volume : Measure ℝ) ((fun z : ℝ => z + -c) ⁻¹'
        ((fun w : ℝ => s⁻¹ * w) ⁻¹' (E ∩ Set.Icc (n : ℝ) (n + 1))))
    rw [measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hs.ne')]
    exact ENNReal.mul_pos
      (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero (inv_ne_zero hs.ne')))).ne' hn.ne'
  · intro x t ht hsub
    apply hav (s⁻¹ * (x + -c)) (s⁻¹ * t) (mul_ne_zero (inv_ne_zero hs.ne') ht)
    intro w hw
    obtain ⟨y, hyA, rfl⟩ := hw
    have hmem : x + t * y ∈ affineCopy x t A :=
      Set.mem_image_of_mem (fun a : ℝ => x + t * a) hyA
    have h3 : s⁻¹ * (x + t * y + -c) ∈ E ∩ Set.Icc (n : ℝ) (n + 1) := hsub hmem
    show s⁻¹ * (x + -c) + s⁻¹ * t * y ∈ E
    have h' : s⁻¹ * (x + -c) + s⁻¹ * t * y = s⁻¹ * (x + t * y + -c) := by ring
    rw [h']
    exact h3.1

theorem reverse : Result → Hypothesis := by
  intro R A hA
  obtain ⟨E, -, hEm, hEpos, hEav⟩ := R A hA 0 1 zero_lt_one
  exact ⟨E, hEm, hEpos, hEav⟩
