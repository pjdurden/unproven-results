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

/-- Every jointly ergodic ×2,×3-invariant probability measure on the circle is Lebesgue
measure, or is carried by the `N`-torsion points (rationals with denominator dividing `N`)
for a single `N ≥ 1`. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ ∃ N : ℕ, 0 < N ∧ μ {x : UnitAddCircle | N • x ≠ 0} = 0)

-- @@ Proof
open MeasureTheory

lemma iterate_timesN_two (x : UnitAddCircle) (k : ℕ) :
    (timesN 2)^[k] x = ((2:ℕ) ^ k) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    show (2:ℕ) • ((2:ℕ) ^ k • x) = (2:ℕ) ^ (k + 1) • x
    first
      | rw [pow_succ', mul_smul]
      | rw [pow_succ', mul_nsmul']

lemma torsion_of_eq (x : UnitAddCircle) {m n : ℕ} (hmn : m ≤ n) (h : m • x = n • x) :
    (n - m) • x = 0 := by
  have hh : (n - m) • x + m • x = m • x := by
    rw [← add_nsmul, Nat.sub_add_cancel hmn, h]
  exact add_right_cancel (hh.trans (zero_add _).symm)

lemma atom_image {μ : Measure UnitAddCircle} (h2 : MeasurePreserving (timesN 2) μ μ)
    (y : UnitAddCircle) (hy : μ {y} ≠ 0) : μ {timesN 2 y} ≠ 0 := by
  intro h0
  have hpre : μ (timesN 2 ⁻¹' {timesN 2 y}) = μ {timesN 2 y} :=
    h2.measure_preimage (measurableSet_singleton _).nullMeasurableSet
  have hsub : ({y} : Set UnitAddCircle) ⊆ timesN 2 ⁻¹' {timesN 2 y} := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact Set.mem_preimage.mpr (Set.mem_singleton _)
  exact hy (measure_mono_null hsub (hpre.trans h0))

lemma atom_torsion {μ : Measure UnitAddCircle} (h2 : MeasurePreserving (timesN 2) μ μ)
    (F : Finset UnitAddCircle) (hF : μ ((F : Set UnitAddCircle)ᶜ) = 0)
    (x : UnitAddCircle) (hx : μ {x} ≠ 0) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  have hiter : ∀ k : ℕ, μ {(timesN 2)^[k] x} ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact atom_image h2 _ ih
  have hmem : ∀ k : ℕ, (timesN 2)^[k] x ∈ F := by
    intro k
    by_contra hk
    apply hiter k
    apply measure_mono_null _ hF
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, Set.mem_compl_iff, Finset.mem_coe]
    exact hk
  obtain ⟨a, b, hab, heq⟩ : ∃ a b : ℕ, a ≠ b ∧ (2:ℕ) ^ a • x = (2:ℕ) ^ b • x := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨(timesN 2)^[k] x, hmem k⟩ : F))
    refine ⟨a, b, hab, ?_⟩
    have h' : (timesN 2)^[a] x = (timesN 2)^[b] x := congrArg Subtype.val h
    rwa [iterate_timesN_two, iterate_timesN_two] at h'
  rcases lt_or_gt_of_ne hab with h | h
  · have hlt : (2:ℕ) ^ a < (2:ℕ) ^ b := by
      first
        | exact Nat.pow_lt_pow_right (by norm_num) h
        | exact pow_lt_pow_right₀ (by norm_num) h
        | (gcongr; norm_num)
    exact ⟨2 ^ b - 2 ^ a, Nat.sub_pos_of_lt hlt, torsion_of_eq x hlt.le heq⟩
  · have hlt : (2:ℕ) ^ b < (2:ℕ) ^ a := by
      first
        | exact Nat.pow_lt_pow_right (by norm_num) h
        | exact pow_lt_pow_right₀ (by norm_num) h
        | (gcongr; norm_num)
    exact ⟨2 ^ a - 2 ^ b, Nat.sub_pos_of_lt hlt, torsion_of_eq x hlt.le heq.symm⟩

theorem main : Hypothesis → Result := by
  intro hyp μ hμ h2 h3 herg
  rcases hyp μ hμ h2 h3 herg with hv | ⟨F, hF⟩
  · exact Or.inl hv
  right
  classical
  have hH : μ ((↑(F.filter (fun x => μ {x} = 0)) : Set UnitAddCircle)) = 0 := by
    rw [← Set.biUnion_of_singleton
      ((↑(F.filter (fun x => μ {x} = 0)) : Set UnitAddCircle))]
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_
    intro y hy
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  have hGc : μ ((↑(F.filter (fun x => μ {x} ≠ 0)) : Set UnitAddCircle)ᶜ) = 0 := by
    apply measure_mono_null _ (measure_union_null hF hH)
    intro z hz
    rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter] at hz
    rw [Set.mem_union]
    by_cases hzF : z ∈ F
    · refine Or.inr ?_
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hzF, ?_⟩
      by_contra hne
      exact hz ⟨hzF, hne⟩
    · refine Or.inl ?_
      rw [Set.mem_compl_iff, Finset.mem_coe]
      exact hzF
  have hn : ∀ z ∈ F.filter (fun x => μ {x} ≠ 0), ∃ n : ℕ, 0 < n ∧ n • z = 0 :=
    fun z hz => atom_torsion h2 F hF z (Finset.mem_filter.mp hz).2
  choose! n hnpos hnz using hn
  refine ⟨∏ z ∈ F.filter (fun x => μ {x} ≠ 0), n z,
    Finset.prod_pos (fun z hz => hnpos z hz), ?_⟩
  apply measure_mono_null _ hGc
  intro y hy
  rw [Set.mem_compl_iff, Finset.mem_coe]
  intro hyG
  rw [Set.mem_setOf_eq] at hy
  apply hy
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n hyG
  rw [hc, mul_comm]
  first
    | rw [mul_smul, hnz y hyG, smul_zero]
    | rw [mul_nsmul', hnz y hyG, smul_zero]
