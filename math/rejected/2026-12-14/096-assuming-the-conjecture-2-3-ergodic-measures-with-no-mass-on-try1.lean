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

/-- If a ×2,×3-invariant, jointly ergodic probability measure on the circle gives no mass
to rational (finite additive order) points, then it is invariant under all rotations. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (∀ x : UnitAddCircle, ∀ q : ℕ, 0 < q → q • x = 0 → μ {x} = 0) →
    ∀ (c : UnitAddCircle) (s : Set UnitAddCircle), MeasurableSet s →
      μ ((fun y => c + y) ⁻¹' s) = μ s

-- @@ Proof
open MeasureTheory

theorem atom_mono (μ : Measure UnitAddCircle) (h2 : MeasurePreserving (timesN 2) μ μ)
    (y : UnitAddCircle) : μ {y} ≤ μ {(2:ℕ) • y} := by
  have hpre : μ (timesN 2 ⁻¹' {(2:ℕ) • y}) = μ {(2:ℕ) • y} :=
    h2.measure_preimage (measurableSet_singleton _).nullMeasurableSet
  rw [← hpre]
  apply measure_mono
  intro z hz
  simp only [Set.mem_singleton_iff] at hz
  subst hz
  exact rfl

theorem atom_iter (μ : Measure UnitAddCircle) (h2 : MeasurePreserving (timesN 2) μ μ)
    (x : UnitAddCircle) : ∀ k : ℕ, μ {x} ≤ μ {(2 ^ k : ℕ) • x}
  | 0 => by simp
  | k + 1 => by
    have := atom_mono μ h2 ((2 ^ k : ℕ) • x)
    rw [pow_succ', ← smul_smul]
    exact (atom_iter μ h2 x k).trans this

theorem tors (x : UnitAddCircle) {j k : ℕ} (hlt : j < k)
    (h : (2 ^ j : ℕ) • x = (2 ^ k : ℕ) • x) :
    ∃ q : ℕ, 0 < q ∧ q • x = 0 := by
  have hlt' : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
  refine ⟨2 ^ k - 2 ^ j, Nat.sub_pos_of_lt hlt', ?_⟩
  have e : (2 ^ k - 2 ^ j) • x + (2 ^ j : ℕ) • x = 0 + (2 ^ j : ℕ) • x := by
    rw [zero_add, ← add_nsmul, Nat.sub_add_cancel hlt'.le, h]
  exact add_right_cancel e

theorem main : Hypothesis → Result := by
  intro H μ hP h2 h3 hE hrat c s hs
  rcases H μ hP h2 h3 hE with hv | ⟨F, hF⟩
  · subst hv
    exact measure_preimage_add _ _ _
  · exfalso
    have hatom : ∃ x ∈ F, μ {x} ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have hF0 : μ (F : Set UnitAddCircle) = 0 := by
        rw [← Set.biUnion_of_singleton (F : Set UnitAddCircle)]
        exact (measure_biUnion_null_iff F.countable_toSet).2 (fun x hx => hcon x hx)
      have hle : μ Set.univ ≤ 0 := by
        calc μ Set.univ
            = μ ((F : Set UnitAddCircle) ∪ (F : Set UnitAddCircle)ᶜ) := by
              rw [Set.union_compl_self]
          _ ≤ μ (F : Set UnitAddCircle) + μ (F : Set UnitAddCircle)ᶜ :=
              measure_union_le _ _
          _ = 0 := by rw [hF0, hF, add_zero]
      rw [measure_univ] at hle
      simp at hle
    obtain ⟨x, -, hx⟩ := hatom
    have hmem : ∀ k : ℕ, (2 ^ k : ℕ) • x ∈ (F : Set UnitAddCircle) := by
      intro k
      by_contra hk
      have h1 : μ {(2 ^ k : ℕ) • x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.2 hk) hF
      exact hx (nonpos_iff_eq_zero.1 ((atom_iter μ h2 x k).trans h1.le))
    have hinj : Function.Injective (fun k : ℕ => (2 ^ k : ℕ) • x) := by
      intro j k hjk
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨q, hq, hqx⟩ := tors x hlt hjk
        exact hx (hrat x q hq hqx)
      · obtain ⟨q, hq, hqx⟩ := tors x hlt hjk.symm
        exact hx (hrat x q hq hqx)
    exact (Set.infinite_of_injective_forall_mem hinj hmem) F.finite_toSet
