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

/-- Every jointly ergodic ×2,×3-invariant probability measure on the circle other than
Lebesgue measure gives zero mass to the points of infinite order (the irrational points). -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    μ ≠ volume → μ {x : UnitAddCircle | ¬ IsOfFinAddOrder x} = 0

-- @@ Proof
open MeasureTheory

theorem two_pow_succ_nsmul (n : ℕ) (x : UnitAddCircle) :
    ((2:ℕ) ^ (n + 1)) • x = (2:ℕ) • (((2:ℕ) ^ n) • x) := by
  rw [pow_succ', mul_nsmul']

theorem singleton_le_double {μ : Measure UnitAddCircle}
    (h2 : MeasurePreserving (timesN 2) μ μ) (x : UnitAddCircle) :
    μ {x} ≤ μ {(2:ℕ) • x} := by
  have hpre : μ (timesN 2 ⁻¹' {(2:ℕ) • x}) = μ {(2:ℕ) • x} :=
    h2.measure_preimage (measurableSet_singleton _).nullMeasurableSet
  rw [← hpre]
  apply measure_mono
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rfl

theorem singleton_le_pow {μ : Measure UnitAddCircle}
    (h2 : MeasurePreserving (timesN 2) μ μ) (x : UnitAddCircle) (n : ℕ) :
    μ {x} ≤ μ {((2:ℕ) ^ n) • x} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [two_pow_succ_nsmul]
    exact ih.trans (singleton_le_double h2 _)

theorem fin_order_of_eq (x : UnitAddCircle) (a b : ℕ) (hlt : a < b)
    (h : ((2:ℕ) ^ a) • x = ((2:ℕ) ^ b) • x) : IsOfFinAddOrder x := by
  have hlt' : (2:ℕ) ^ a < (2:ℕ) ^ b := Nat.pow_lt_pow_right (by norm_num) hlt
  have hle : (2:ℕ) ^ a ≤ (2:ℕ) ^ b := hlt'.le
  have hpos : 0 < (2:ℕ) ^ b - (2:ℕ) ^ a := Nat.sub_pos_of_lt hlt'
  have h0 : ((2:ℕ) ^ b - (2:ℕ) ^ a) • x = 0 := by
    have e : ((2:ℕ) ^ b - (2:ℕ) ^ a) • x + ((2:ℕ) ^ a) • x = 0 + ((2:ℕ) ^ a) • x := by
      rw [zero_add, ← add_nsmul, Nat.sub_add_cancel hle, h]
    exact add_right_cancel e
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hpos, h0⟩

theorem fin_order_of_atom {μ : Measure UnitAddCircle}
    (h2 : MeasurePreserving (timesN 2) μ μ) (F : Finset UnitAddCircle)
    (hF : μ ((F : Set UnitAddCircle)ᶜ) = 0) (x : UnitAddCircle) (hx : μ {x} ≠ 0) :
    IsOfFinAddOrder x := by
  have mem : ∀ n : ℕ, ((2:ℕ) ^ n) • x ∈ F := by
    intro n
    by_contra hn
    apply hx
    refine le_antisymm ?_ (by simp)
    calc μ {x} ≤ μ {((2:ℕ) ^ n) • x} := singleton_le_pow h2 x n
      _ ≤ μ ((F : Set UnitAddCircle)ᶜ) := by
          apply measure_mono
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          first
          | exact hn
          | simpa using hn
      _ = 0 := hF
  let g : ℕ → {y // y ∈ F} := fun n => ⟨((2:ℕ) ^ n) • x, mem n⟩
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hab' : ((2:ℕ) ^ a) • x = ((2:ℕ) ^ b) • x := congrArg Subtype.val hab
  rcases lt_or_gt_of_ne hne with h | h
  · exact fin_order_of_eq x a b h hab'
  · exact fin_order_of_eq x b a h hab'.symm

theorem main : Hypothesis → Result := by
  intro H μ hP h2 h3 he hne
  rcases H μ hP h2 h3 he with h | ⟨F, hF⟩
  · exact absurd h hne
  · have hSF : μ ({x : UnitAddCircle | ¬ IsOfFinAddOrder x} ∩ (F : Set UnitAddCircle)) = 0 := by
      have hc : ({x : UnitAddCircle | ¬ IsOfFinAddOrder x} ∩ (F : Set UnitAddCircle)).Countable :=
        (F.finite_toSet.subset Set.inter_subset_right).countable
      have h0 : μ (⋃ y ∈ ({x : UnitAddCircle | ¬ IsOfFinAddOrder x} ∩ (F : Set UnitAddCircle)),
          ({y} : Set UnitAddCircle)) = 0 := by
        refine (measure_biUnion_null_iff hc).mpr ?_
        intro y hy
        by_contra hyz
        exact (show ¬ IsOfFinAddOrder y from hy.1) (fin_order_of_atom h2 F hF y hyz)
      rwa [Set.biUnion_of_singleton] at h0
    refine measure_mono_null ?_ (measure_union_null hSF hF)
    intro y hy
    by_cases hyF : y ∈ (F : Set UnitAddCircle)
    · exact Or.inl ⟨hy, hyF⟩
    · exact Or.inr hyF
