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

/-- Every atomless, jointly ergodic, ×2- and ×3-invariant probability measure on the
circle is invariant under multiplication by every positive integer `n`. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (∀ x : UnitAddCircle, μ {x} = 0) →
    ∀ n : ℕ, 0 < n → MeasurePreserving (timesN n) μ μ

-- @@ Proof
open MeasureTheory

theorem volume_timesN_preserving (n : ℕ) (hn : 0 < n) :
    MeasurePreserving (timesN n) (volume : Measure UnitAddCircle) volume := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · exact (AddCircle.ergodic_nsmul (T := 1) h1).toMeasurePreserving
  · have hn1 : n = 1 := by omega
    subst hn1
    have e : timesN 1 = id := by
      funext x
      simp [timesN]
    rw [e]
    exact MeasurePreserving.id _

theorem finset_null_of_no_atoms (μ : Measure UnitAddCircle)
    (hat : ∀ x : UnitAddCircle, μ {x} = 0) (G : Finset UnitAddCircle) :
    μ (G : Set UnitAddCircle) = 0 := by
  refine Finset.induction_on G ?_ ?_
  · simp
  · intro a s _ ih
    rw [Finset.coe_insert]
    refine nonpos_iff_eq_zero.mp ?_
    calc μ (insert a (s : Set UnitAddCircle))
        ≤ μ {a} + μ (s : Set UnitAddCircle) := by
          rw [Set.insert_eq]
          exact measure_union_le _ _
      _ = 0 := by rw [hat a, ih, add_zero]

theorem main : Hypothesis → Result := by
  intro h μ hP h2 h3 he hat n hn
  rcases h μ hP h2 h3 he with hμ | ⟨F, hF⟩
  · subst hμ
    exact volume_timesN_preserving n hn
  · exfalso
    have h1 : μ (F : Set UnitAddCircle) = 0 := finset_null_of_no_atoms μ hat F
    have hle : μ Set.univ ≤ μ (F : Set UnitAddCircle) + μ ((F : Set UnitAddCircle)ᶜ) := by
      rw [← Set.union_compl_self (F : Set UnitAddCircle)]
      exact measure_union_le _ _
    rw [measure_univ, h1, hF, add_zero] at hle
    simp at hle
