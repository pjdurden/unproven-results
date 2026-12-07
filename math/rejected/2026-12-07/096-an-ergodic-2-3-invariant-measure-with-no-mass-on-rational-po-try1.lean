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

/-- Any ergodic ×2,×3-invariant Borel probability measure on the circle that gives
zero mass to every point of finite order (every rational point) is Lebesgue measure. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (∀ x : UnitAddCircle, ∀ n : ℕ, 0 < n → n • x = 0 → μ {x} = 0) →
    μ = volume

-- @@ Proof
open MeasureTheory

lemma mass_mono (μ : Measure UnitAddCircle) (h2 : MeasurePreserving (timesN 2) μ μ)
    (y : UnitAddCircle) : μ {y} ≤ μ {(2:ℕ) • y} := by
  have hm : MeasurableSet ({(2:ℕ) • y} : Set UnitAddCircle) := measurableSet_singleton _
  calc μ {y} ≤ μ (timesN 2 ⁻¹' {(2:ℕ) • y}) := by
        apply measure_mono
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        show timesN 2 y ∈ ({(2:ℕ) • y} : Set UnitAddCircle)
        exact Set.mem_singleton_iff.mpr rfl
    _ = μ {(2:ℕ) • y} := h2.measure_preimage hm.nullMeasurableSet

lemma mass_orbit (μ : Measure UnitAddCircle) (h2 : MeasurePreserving (timesN 2) μ μ)
    (x : UnitAddCircle) : ∀ k : ℕ, μ {x} ≤ μ {(2^k : ℕ) • x}
  | 0 => by simp
  | k+1 => by
    have h := mass_mono μ h2 ((2^k : ℕ) • x)
    rw [smul_smul, ← pow_succ'] at h
    exact (mass_orbit μ h2 x k).trans h

lemma torsion_of_eq (x : UnitAddCircle) {i j : ℕ} (hij : i < j)
    (h : (2^i : ℕ) • x = (2^j : ℕ) • x) : (2^j - 2^i : ℕ) • x = 0 ∧ 0 < 2^j - 2^i := by
  have hlt : 2^i < 2^j := Nat.pow_lt_pow_right (by norm_num) hij
  refine ⟨?_, Nat.sub_pos_of_lt hlt⟩
  have h2 : (2^j - 2^i : ℕ) • x + (2^i : ℕ) • x = (2^i : ℕ) • x := by
    rw [← add_nsmul, Nat.sub_add_cancel hlt.le, h]
  have h3 : (2^j - 2^i : ℕ) • x + (2^i : ℕ) • x = 0 + (2^i : ℕ) • x :=
    h2.trans (zero_add _).symm
  exact add_right_cancel h3

theorem main : Hypothesis → Result := by
  intro H μ hP h2 h3 herg hno
  rcases H μ hP h2 h3 herg with h | ⟨F, hF⟩
  · exact h
  exfalso
  have hFpos : ∃ x ∈ F, μ {x} ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ x ∈ F, μ {x} = 0 := by
      intro x hx
      by_contra hne
      exact hcon ⟨x, hx, hne⟩
    have h1 : μ (F : Set UnitAddCircle) = 0 := by
      have hb := measure_biUnion_finset_le (μ := μ) F (fun x => ({x} : Set UnitAddCircle))
      have hU : (⋃ x ∈ F, ({x} : Set UnitAddCircle)) = (F : Set UnitAddCircle) := by
        ext y; simp
      rw [hU] at hb
      exact le_zero_iff.mp (hb.trans (le_of_eq (Finset.sum_eq_zero fun i hi => hcon' i hi)))
    have huniv : μ Set.univ ≤ μ (F : Set UnitAddCircle) + μ ((F : Set UnitAddCircle)ᶜ) := by
      calc μ Set.univ = μ ((F : Set UnitAddCircle) ∪ (F : Set UnitAddCircle)ᶜ) := by
            rw [Set.union_compl_self]
        _ ≤ μ (F : Set UnitAddCircle) + μ ((F : Set UnitAddCircle)ᶜ) := measure_union_le _ _
    rw [h1, hF, measure_univ] at huniv
    simp at huniv
  obtain ⟨x0, _, hx0⟩ := hFpos
  have hpos : ∀ k : ℕ, ((2^k : ℕ) • x0) ∈ (F : Set UnitAddCircle) := by
    intro k
    by_contra hk
    have hle : μ {(2^k : ℕ) • x0} ≤ μ ((F : Set UnitAddCircle)ᶜ) :=
      measure_mono (Set.singleton_subset_iff.mpr (Set.mem_compl hk))
    rw [hF] at hle
    exact hx0 (le_zero_iff.mp ((mass_orbit μ h2 x0 k).trans hle))
  have : Finite (F : Set UnitAddCircle) := (Finset.finite_toSet F).to_subtype
  let f : ℕ → (F : Set UnitAddCircle) := fun k => ⟨(2^k : ℕ) • x0, hpos k⟩
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hv : (2^i : ℕ) • x0 = (2^j : ℕ) • x0 := congrArg Subtype.val hfij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨h0, hp⟩ := torsion_of_eq x0 hlt hv
    exact hx0 (hno x0 _ hp h0)
  · obtain ⟨h0, hp⟩ := torsion_of_eq x0 hlt hv.symm
    exact hx0 (hno x0 _ hp h0)
