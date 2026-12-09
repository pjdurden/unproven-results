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

/-- The rational points `q mod 1` of the circle. -/
def rationalPoints : Set UnitAddCircle :=
  Set.range (fun q : ℚ => (((q : ℝ)) : UnitAddCircle))

/-- Every ergodic ×2 ×3-invariant probability measure on the circle other than
Lebesgue measure is concentrated on the rational points. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    μ ≠ volume →
    μ (rationalPointsᶜ) = 0

-- @@ Proof
open MeasureTheory

lemma torsion_rat (x : UnitAddCircle) (h : IsOfFinAddOrder x) :
    ∃ q : ℚ, (((q : ℝ)) : UnitAddCircle) = x := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, ((r : UnitAddCircle)) = x := QuotientAddGroup.mk_surjective x
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  have h0 : ((((n : ℝ) * r : ℝ)) : UnitAddCircle) = 0 := by
    rw [← nsmul_eq_mul]
    first
      | exact (AddCircle.coe_nsmul).trans hnx
      | exact (QuotientAddGroup.mk_nsmul _ _).trans hnx
      | exact (map_nsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) n r).trans hnx
  have h1 : ∃ k : ℤ, k • (1:ℝ) = (n:ℝ) * r := by
    first
      | exact AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h0)
      | exact (AddCircle.coe_eq_zero_iff 1).1 h0
      | exact AddCircle.coe_eq_zero_iff.1 h0
  obtain ⟨k, hk⟩ := h1
  rw [zsmul_eq_mul, mul_one] at hk
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨(k:ℚ) / (n:ℚ), ?_⟩
  have hr : ((((k:ℚ) / (n:ℚ) : ℚ)) : ℝ) = r := by
    push_cast
    rw [div_eq_iff hn', hk]
    ring
  rw [hr]

lemma tors_of_eq {x : UnitAddCircle} {m n : ℕ} (h : m < n)
    (he : (2:ℕ)^m • x = (2:ℕ)^n • x) : IsOfFinAddOrder x := by
  have hlt : (2:ℕ)^m < (2:ℕ)^n := by
    first
      | exact pow_lt_pow_right₀ (by norm_num) h
      | exact Nat.pow_lt_pow_right (by norm_num) h
      | exact Nat.pow_lt_pow_of_lt (by norm_num) h
      | exact (Nat.pow_lt_pow_iff_right (by norm_num)).2 h
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨(2:ℕ)^n - (2:ℕ)^m, Nat.sub_pos_of_lt hlt, ?_⟩
  have h1 : ((2:ℕ)^n - (2:ℕ)^m) • x + (2:ℕ)^m • x = (2:ℕ)^n • x := by
    rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
  rw [← he] at h1
  exact add_right_cancel (h1.trans (zero_add _).symm)

lemma atom_torsion (μ : Measure UnitAddCircle) (h2 : MeasurePreserving (timesN 2) μ μ)
    (F : Finset UnitAddCircle) (hF : μ ((F : Set UnitAddCircle)ᶜ) = 0)
    (x : UnitAddCircle) (hx : μ {x} ≠ 0) : IsOfFinAddOrder x := by
  have hms : ∀ y : UnitAddCircle, MeasurableSet ({y} : Set UnitAddCircle) := by
    intro y
    first
      | exact measurableSet_singleton y
      | exact isClosed_singleton.measurableSet
  have step : ∀ y : UnitAddCircle, μ {y} ≤ μ {timesN 2 y} := by
    intro y
    calc μ {y} ≤ μ (timesN 2 ⁻¹' {timesN 2 y}) :=
          measure_mono (fun z hz => by
            rw [Set.mem_singleton_iff.1 hz]
            exact Set.mem_preimage.2 (Set.mem_singleton _))
      _ = μ {timesN 2 y} := by
          first
            | exact h2.measure_preimage (hms _).nullMeasurableSet
            | exact h2.measure_preimage (hms _)
  have hpow : ∀ n : ℕ, μ {x} ≤ μ {(2:ℕ)^n • x} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : timesN 2 ((2:ℕ)^n • x) = (2:ℕ)^(n+1) • x := by
        first
          | (show (2:ℕ) • ((2:ℕ)^n • x) = (2:ℕ)^(n+1) • x
             rw [two_nsmul, ← add_nsmul, pow_succ, mul_two])
          | simp only [timesN, smul_smul, pow_succ']
          | simp [timesN, pow_succ, mul_comm, smul_smul]
      calc μ {x} ≤ μ {(2:ℕ)^n • x} := ih
        _ ≤ μ {timesN 2 ((2:ℕ)^n • x)} := step _
        _ = μ {(2:ℕ)^(n+1) • x} := by rw [heq]
  have hmem : ∀ n : ℕ, ((2:ℕ)^n • x) ∈ (F : Set UnitAddCircle) := by
    intro n
    by_contra hn
    have h0 : μ {(2:ℕ)^n • x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_compl hn)) hF
    exact hx (nonpos_iff_eq_zero.1 ((hpow n).trans h0.le))
  haveI : Finite (F : Set UnitAddCircle) := F.finite_toSet.to_subtype
  let f : ℕ → (F : Set UnitAddCircle) := fun n => ⟨(2:ℕ)^n • x, hmem n⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq' : (2:ℕ)^a • x = (2:ℕ)^b • x := congrArg Subtype.val hfab
  rcases lt_or_gt_of_ne hab with h | h
  · exact tors_of_eq h heq'
  · exact tors_of_eq h heq'.symm

theorem main : Hypothesis → Result := by
  intro H μ hP h2 h3 hE hne
  rcases H μ hP h2 h3 hE with h | ⟨F, hF⟩
  · exact absurd h hne
  · haveI : Finite (F : Set UnitAddCircle) := F.finite_toSet.to_subtype
    apply measure_mono_null (t := ((F : Set UnitAddCircle)ᶜ ∪
      ⋃ y : (F : Set UnitAddCircle), (({y.1} : Set UnitAddCircle) ∩ rationalPointsᶜ)))
    · intro z hz
      by_cases hzF : z ∈ (F : Set UnitAddCircle)
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨z, hzF⟩, Set.mem_singleton z, hz⟩)
      · exact Or.inl hzF
    · refine measure_union_null hF (measure_iUnion_null fun y => ?_)
      by_cases hy : μ {y.1} = 0
      · exact measure_mono_null Set.inter_subset_left hy
      · have hq := torsion_rat _ (atom_torsion μ h2 F hF y.1 hy)
        refine measure_mono_null (t := (∅ : Set UnitAddCircle)) (fun z hz => ?_) measure_empty
        obtain ⟨hz1, hz2⟩ := hz
        rw [Set.mem_singleton_iff] at hz1
        subst hz1
        exact (hz2 hq).elim
