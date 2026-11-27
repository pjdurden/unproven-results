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

/-- Every jointly ergodic ×2 ×3-invariant probability measure on the circle is Lebesgue
or is concentrated on rational points (points of finite additive order). -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ μ {x : UnitAddCircle | ¬ IsOfFinAddOrder x} = 0)

-- @@ Proof
open MeasureTheory

lemma iterate_timesN_two (k : ℕ) (x : UnitAddCircle) :
    (timesN 2)^[k] x = (2 ^ k : ℕ) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    show (2 : ℕ) • ((2 ^ k : ℕ) • x) = (2 ^ (k + 1) : ℕ) • x
    first
    | (rw [smul_smul]; congr 1; ring)
    | (rw [← mul_nsmul']; congr 1; ring)
    | (rw [← mul_nsmul]; congr 1; ring)
    | (simp [pow_succ, mul_nsmul, smul_smul, mul_comm])

lemma pow_smul_ne (x : UnitAddCircle) (hx : ¬ IsOfFinAddOrder x) {i j : ℕ} (hij : i < j) :
    (2 ^ i : ℕ) • x ≠ (2 ^ j : ℕ) • x := by
  intro h
  apply hx
  have hlt : 2 ^ i < 2 ^ j := by
    first
    | exact Nat.pow_lt_pow_right (by norm_num) hij
    | exact pow_lt_pow_right₀ (by norm_num) hij
    | exact Nat.pow_lt_pow_of_lt (by norm_num) hij
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ j = 2 ^ i + d := ⟨2 ^ j - 2 ^ i, (Nat.add_sub_of_le hlt.le).symm⟩
  have hdpos : 0 < d := by
    have : d = 2 ^ j - 2 ^ i := by rw [hd, Nat.add_sub_cancel_left]
    rw [this]
    exact Nat.sub_pos_of_lt hlt
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨d, hdpos, ?_⟩
  have h2 : (2 ^ i : ℕ) • x + d • x = (2 ^ i : ℕ) • x + 0 := by
    rw [add_zero, ← add_nsmul, ← hd]
    exact h.symm
  exact add_left_cancel h2

lemma atom_finOrder (μ : Measure UnitAddCircle) (hP : IsProbabilityMeasure μ)
    (h2 : MeasurePreserving (timesN 2) μ μ) (x : UnitAddCircle) (hx : μ {x} ≠ 0) :
    IsOfFinAddOrder x := by
  haveI := hP
  by_contra hfin
  have hge : ∀ k : ℕ, μ {x} ≤ μ {(2 ^ k : ℕ) • x} := by
    intro k
    have hk := h2.iterate k
    have e := Measure.map_apply (μ := μ) hk.measurable
      (measurableSet_singleton ((timesN 2)^[k] x))
    rw [hk.map_eq] at e
    calc μ {x} ≤ μ ((timesN 2)^[k] ⁻¹' {(timesN 2)^[k] x}) :=
          measure_mono (Set.singleton_subset_iff.mpr
            (Set.mem_preimage.mpr (Set.mem_singleton _)))
      _ = μ {(timesN 2)^[k] x} := e.symm
      _ = μ {(2 ^ k : ℕ) • x} := by rw [iterate_timesN_two]
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun k : ℕ => ({(2 ^ k : ℕ) • x} : Set UnitAddCircle))) := by
    intro i j hij
    show Disjoint ({(2 ^ i : ℕ) • x} : Set UnitAddCircle) {(2 ^ j : ℕ) • x}
    first
    | rw [Set.disjoint_singleton]
    | rw [Set.disjoint_singleton_left, Set.mem_singleton_iff]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact pow_smul_ne x hfin h
    · exact fun e => pow_smul_ne x hfin h e.symm
  have hU := measure_iUnion (μ := μ) hdisj (fun k => measurableSet_singleton _)
  have hle : (⊤ : ENNReal) ≤ ∑' k : ℕ, μ {(2 ^ k : ℕ) • x} := by
    calc (⊤ : ENNReal) = ∑' _k : ℕ, μ {x} := by
          first
          | exact (ENNReal.tsum_const_eq_top_of_ne_zero hx).symm
          | (symm; simp [ENNReal.tsum_const, hx])
      _ ≤ ∑' k : ℕ, μ {(2 ^ k : ℕ) • x} := by
        first
        | exact ENNReal.tsum_le_tsum hge
        | exact ENNReal.tsum_le_tsum (fun k => hge k)
        | exact Summable.tsum_le_tsum hge ENNReal.summable ENNReal.summable
        | exact tsum_le_tsum hge ENNReal.summable ENNReal.summable
  have hfin' : μ (⋃ k : ℕ, ({(2 ^ k : ℕ) • x} : Set UnitAddCircle)) ≠ ⊤ :=
    measure_ne_top μ _
  exact hfin' (hU.trans (top_le_iff.mp hle))

lemma nontorsion_null_of_finite (μ : Measure UnitAddCircle) (hP : IsProbabilityMeasure μ)
    (h2 : MeasurePreserving (timesN 2) μ μ) (F : Finset UnitAddCircle)
    (hF : μ ((F : Set UnitAddCircle)ᶜ) = 0) :
    μ {x : UnitAddCircle | ¬ IsOfFinAddOrder x} = 0 := by
  have ht : ∀ i : {y // y ∈ F},
      μ ({(i : UnitAddCircle)} ∩ {x : UnitAddCircle | ¬ IsOfFinAddOrder x}) = 0 := by
    intro i
    by_cases hi : IsOfFinAddOrder (i : UnitAddCircle)
    · have hempty :
          ({(i : UnitAddCircle)} ∩ {x : UnitAddCircle | ¬ IsOfFinAddOrder x}) = ∅ := by
        apply Set.subset_empty_iff.mp
        intro y hy
        have hyi : y = (i : UnitAddCircle) := Set.mem_singleton_iff.mp hy.1
        have hfy : IsOfFinAddOrder y := by rw [hyi]; exact hi
        exact absurd hfy hy.2
      rw [hempty, measure_empty]
    · have hsub1 : ({(i : UnitAddCircle)} ∩ {x : UnitAddCircle | ¬ IsOfFinAddOrder x})
          ⊆ {(i : UnitAddCircle)} := fun y hy => hy.1
      refine measure_mono_null hsub1 ?_
      by_contra hne
      exact hi (atom_finOrder μ hP h2 _ hne)
  have hsub : {x : UnitAddCircle | ¬ IsOfFinAddOrder x} ⊆
      (F : Set UnitAddCircle)ᶜ ∪ ⋃ i : {y // y ∈ F},
        ({(i : UnitAddCircle)} ∩ {x : UnitAddCircle | ¬ IsOfFinAddOrder x}) := by
    intro y hy
    by_cases hyF : y ∈ F
    · exact Set.mem_union_right _
        (Set.mem_iUnion.mpr ⟨⟨y, hyF⟩, Set.mem_inter (Set.mem_singleton y) hy⟩)
    · exact Set.mem_union_left _ (Set.mem_compl (fun h => hyF (Finset.mem_coe.mp h)))
  exact measure_mono_null hsub (measure_union_null hF (measure_iUnion_null ht))

theorem main : Hypothesis → Result := by
  intro hH μ hP h2 h3 herg
  rcases hH μ hP h2 h3 herg with hv | ⟨F, hF⟩
  · exact Or.inl hv
  · exact Or.inr (nontorsion_null_of_finite μ hP h2 F hF)
