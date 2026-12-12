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

/-- Every ergodic ×2 ×3-invariant probability measure on the circle is Lebesgue, or is
carried by finitely many points of finite order (rational points). -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ ∃ F : Finset UnitAddCircle,
        (∀ x ∈ F, IsOfFinAddOrder x) ∧ μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Proof
open MeasureTheory

lemma atom_double (μ : Measure UnitAddCircle) (h2 : MeasurePreserving (timesN 2) μ μ)
    (y : UnitAddCircle) (hy : μ {y} ≠ 0) : μ {(2:ℕ) • y} ≠ 0 := by
  have hpre := h2.measure_preimage (measurableSet_singleton ((2:ℕ) • y)).nullMeasurableSet
  have hsub : ({y} : Set UnitAddCircle) ⊆ timesN 2 ⁻¹' {(2:ℕ) • y} := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    first
    | exact rfl
    | (show timesN 2 z = (2:ℕ) • z; rfl)
    | simp [timesN]
  intro h0
  apply hy
  apply measure_mono_null hsub
  rw [hpre]
  exact h0

lemma atom_pow (μ : Measure UnitAddCircle) (h2 : MeasurePreserving (timesN 2) μ μ)
    (x : UnitAddCircle) (hx : μ {x} ≠ 0) : ∀ k : ℕ, μ {((2:ℕ) ^ k) • x} ≠ 0 := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have e : ((2:ℕ) ^ (k + 1)) • x = (2:ℕ) • (((2:ℕ) ^ k) • x) := by
      first
      | rw [pow_succ', mul_smul]
      | simp only [pow_succ', mul_smul]
      | rw [pow_succ', mul_nsmul']
      | rw [pow_succ, mul_nsmul]
      | (rw [pow_succ']; exact mul_nsmul' _ _ _)
    rw [e]
    exact atom_double μ h2 _ ih

lemma atom_mem (μ : Measure UnitAddCircle) (F : Finset UnitAddCircle)
    (hF : μ ((F : Set UnitAddCircle)ᶜ) = 0) (p : UnitAddCircle) (hp : μ {p} ≠ 0) :
    p ∈ F := by
  by_contra h
  apply hp
  apply measure_mono_null _ hF
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst hz
  rw [Set.mem_compl_iff, Finset.mem_coe]
  exact h

lemma torsion_of_eq (x : UnitAddCircle) {a b : ℕ} (hab : a < b)
    (h : ((2:ℕ) ^ b) • x = ((2:ℕ) ^ a) • x) : IsOfFinAddOrder x := by
  have hlt : (2:ℕ) ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have h1 : ((2:ℕ) ^ b - 2 ^ a) • x + ((2:ℕ) ^ a) • x = 0 + ((2:ℕ) ^ a) • x := by
    rw [← add_nsmul, Nat.sub_add_cancel hlt.le, h, zero_add]
  have h0 := add_right_cancel h1
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, Nat.sub_pos_of_lt hlt, h0⟩

lemma torsion_of_atom (μ : Measure UnitAddCircle) (h2 : MeasurePreserving (timesN 2) μ μ)
    (F : Finset UnitAddCircle) (hF : μ ((F : Set UnitAddCircle)ᶜ) = 0)
    (x : UnitAddCircle) (hx : μ {x} ≠ 0) : IsOfFinAddOrder x := by
  have hmem : ∀ k : ℕ, ((2:ℕ) ^ k) • x ∈ F :=
    fun k => atom_mem μ F hF _ (atom_pow μ h2 x hx k)
  haveI : Finite (F : Set UnitAddCircle) := F.finite_toSet.to_subtype
  let f : ℕ → (F : Set UnitAddCircle) :=
    fun k => ⟨((2:ℕ) ^ k) • x, Finset.mem_coe.mpr (hmem k)⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' : ((2:ℕ) ^ a) • x = ((2:ℕ) ^ b) • x := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hab with h | h
  · exact torsion_of_eq x h he'.symm
  · exact torsion_of_eq x h he'

theorem main : Hypothesis → Result := by
  intro H μ hP h2 h3 hE
  rcases H μ hP h2 h3 hE with h | ⟨F, hF⟩
  · exact Or.inl h
  · right
    classical
    refine ⟨F.filter (fun x => μ {x} ≠ 0), ?_, ?_⟩
    · intro x hx
      exact torsion_of_atom μ h2 F hF x (Finset.mem_filter.mp hx).2
    · apply measure_mono_null (t := (F : Set UnitAddCircle)ᶜ ∪
        ((F.filter (fun x => μ {x} = 0) : Finset UnitAddCircle) : Set UnitAddCircle))
      · intro z hz
        rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter] at hz
        by_cases hzF : z ∈ F
        · right
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨hzF, ?_⟩
          by_contra hne
          exact hz ⟨hzF, hne⟩
        · left
          rw [Set.mem_compl_iff, Finset.mem_coe]
          exact hzF
      · apply measure_union_null hF
        rw [← Set.biUnion_of_singleton
          ((F.filter (fun x => μ {x} = 0) : Finset UnitAddCircle) : Set UnitAddCircle)]
        rw [measure_biUnion_null_iff (Finset.finite_toSet _).countable]
        intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        exact hi.2

theorem reverse : Result → Hypothesis := by
  intro R μ hP h2 h3 hE
  rcases R μ hP h2 h3 hE with h | ⟨F, _, hF⟩
  · exact Or.inl h
  · exact Or.inr ⟨F, hF⟩
