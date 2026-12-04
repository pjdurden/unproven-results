-- @@ Hyp
open MeasureTheory

/-- Multiplication by `n` on the circle `ℝ/ℤ` (as `UnitAddCircle = AddCircle 1`). -/
def timesN (n : ℕ) : UnitAddCircle → UnitAddCircle := fun x => n • x

/-- `μ` is ergodic for the joint ×2, ×3 action: every measurable set that is
invariant under both maps is null or conull. -/
def JointlyErgodic23 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 2 ⁻¹' s = s → timesN 3 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Furstenberg's ×2 ×3 conjecture: an ergodic Borel probability measure on the circle
that is invariant under ×2 and ×3 is either Lebesgue (Haar) measure or is supported
on a finite set. -/
def Hypothesis : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Stmt
open MeasureTheory

/-- Every ergodic ×2 ×3-invariant Borel probability measure on the circle other than
Lebesgue measure is concentrated on points of finite additive order (rational points). -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    μ ≠ volume →
    μ {x : UnitAddCircle | ¬ IsOfFinAddOrder x} = 0

-- @@ Proof
open MeasureTheory

theorem main : Hypothesis → Result := by
  intro H μ hP h2 h3 hE hne
  rcases H μ hP h2 h3 hE with h | ⟨F, hF⟩
  · exact absurd h hne
  -- atoms lie in F
  have hatom : ∀ y : UnitAddCircle, 0 < μ {y} → y ∈ F := by
    intro y hy
    by_contra hyF
    have hle : μ {y} ≤ μ ((F : Set UnitAddCircle)ᶜ) :=
      measure_mono (Set.singleton_subset_iff.mpr (by simpa using hyF))
    rw [hF] at hle
    exact absurd hy (not_lt.mpr hle)
  -- doubling does not shrink atoms
  have hstep : ∀ y : UnitAddCircle, μ {y} ≤ μ {(2:ℕ) • y} := by
    intro y
    calc μ {y} ≤ μ (timesN 2 ⁻¹' {(2:ℕ) • y}) := by
          apply measure_mono
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          subst hz
          show timesN 2 z = (2:ℕ) • z
          rfl
      _ = μ {(2:ℕ) • y} := by
          first
            | exact h2.measure_preimage (measurableSet_singleton _).nullMeasurableSet
            | exact h2.measure_preimage (measurableSet_singleton _)
  have hiter : ∀ (y : UnitAddCircle) (k : ℕ), μ {y} ≤ μ {(2 ^ k : ℕ) • y} := by
    intro y k
    induction k with
    | zero => simp
    | succ k ih =>
      calc μ {y} ≤ μ {(2 ^ k : ℕ) • y} := ih
        _ ≤ μ {(2:ℕ) • ((2 ^ k : ℕ) • y)} := hstep _
        _ = μ {(2 ^ (k + 1) : ℕ) • y} := by rw [smul_smul, ← pow_succ']
  -- atoms are torsion
  have htors : ∀ x : UnitAddCircle, 0 < μ {x} → IsOfFinAddOrder x := by
    intro x hx
    have hmem : ∀ k : ℕ, (2 ^ k : ℕ) • x ∈ F :=
      fun k => hatom _ (lt_of_lt_of_le hx (hiter x k))
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨(2 ^ k : ℕ) • x, hmem k⟩ : F))
    have he' : (2 ^ a : ℕ) • x = (2 ^ b : ℕ) • x := congrArg Subtype.val he
    have key : ∀ a b : ℕ, a < b → (2 ^ a : ℕ) • x = (2 ^ b : ℕ) • x →
        ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
      intro a b hlt heq
      have hpow : 2 ^ a < 2 ^ b := by
        first
          | exact Nat.pow_lt_pow_right (by norm_num) hlt
          | exact pow_lt_pow_right₀ (by norm_num) hlt
          | (gcongr; norm_num)
      refine ⟨2 ^ b - 2 ^ a, Nat.sub_pos_of_lt hpow, ?_⟩
      have hsplit : (2 ^ b : ℕ) = 2 ^ a + (2 ^ b - 2 ^ a) :=
        (Nat.add_sub_of_le hpow.le).symm
      have hsum : (2 ^ a : ℕ) • x + (2 ^ b - 2 ^ a) • x = (2 ^ a : ℕ) • x + 0 := by
        rw [← add_nsmul, ← hsplit, add_zero, heq]
      exact add_left_cancel hsum
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b hlt he'
    · exact key b a hlt he'.symm
  -- conclusion
  have hsub : {x : UnitAddCircle | ¬ IsOfFinAddOrder x} ⊆
      (F : Set UnitAddCircle)ᶜ ∪
        ⋃ y : F, ({(y : UnitAddCircle)} ∩ {x : UnitAddCircle | ¬ IsOfFinAddOrder x}) := by
    intro z hz
    by_cases hzF : z ∈ F
    · right
      exact Set.mem_iUnion.mpr ⟨⟨z, hzF⟩, Set.mem_singleton z, hz⟩
    · left
      exact hzF
  refine measure_mono_null hsub ?_
  refine measure_union_null hF ?_
  refine measure_iUnion_null (fun y => ?_)
  by_cases hy : 0 < μ {(y : UnitAddCircle)}
  · have hfin := htors _ hy
    apply measure_mono_null _ measure_empty
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [Set.mem_singleton_iff] at hz1
    subst hz1
    exact (hz2 hfin).elim
  · exact measure_mono_null Set.inter_subset_left
      (nonpos_iff_eq_zero.mp (not_lt.mp hy))
