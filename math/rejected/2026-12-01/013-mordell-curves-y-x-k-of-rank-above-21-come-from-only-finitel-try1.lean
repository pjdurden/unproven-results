-- @@ Hyp
/-- The Mordell–Weil rank of a Weierstrass curve over `ℚ`, i.e. the `ℤ`-rank of the group
of rational points (including the point at infinity), as a cardinal. -/
def mwRank (W : WeierstrassCurve ℚ) : Cardinal :=
  Module.rank ℤ W.toAffine.Point

/-- Only finitely many elliptic curves over `ℚ`, up to `ℚ`-isomorphism (admissible change
of variables), have rank greater than 21. -/
def Hypothesis : Prop :=
  ∃ S : Finset (WeierstrassCurve ℚ),
    ∀ W : WeierstrassCurve ℚ, W.IsElliptic → (21 : Cardinal) < mwRank W →
      ∃ E ∈ S, ∃ C : WeierstrassCurve.VariableChange ℚ, W = C • E

-- @@ Stmt
/-- The Mordell curve `y² = x³ + k`. -/
def mordell (k : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := k }

/-- `k` is sixth-power-free: the only integers whose sixth power divides `k` are units. -/
def SixthPowerFree (k : ℤ) : Prop := ∀ m : ℤ, m ^ 6 ∣ k → IsUnit m

/-- Only finitely many nonzero sixth-power-free integers `k` give a Mordell curve
`y² = x³ + k` of rank greater than 21. -/
def Result : Prop :=
  {k : ℤ | k ≠ 0 ∧ SixthPowerFree k ∧ (21 : Cardinal) < mwRank (mordell (k : ℚ))}.Finite

-- @@ Proof
lemma mordell_a₁ (k : ℚ) : (mordell k).a₁ = 0 := rfl
lemma mordell_a₂ (k : ℚ) : (mordell k).a₂ = 0 := rfl
lemma mordell_a₃ (k : ℚ) : (mordell k).a₃ = 0 := rfl
lemma mordell_a₄ (k : ℚ) : (mordell k).a₄ = 0 := rfl
lemma mordell_a₆ (k : ℚ) : (mordell k).a₆ = k := rfl

lemma mordell_isElliptic (k : ℚ) (hk : k ≠ 0) : (mordell k).IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  have hΔ : (mordell k).Δ = -432 * k ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, mordell_a₁, mordell_a₂, mordell_a₃,
      mordell_a₄, mordell_a₆]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)⟩

lemma mordell_eq_smul {k k' : ℚ} (C : WeierstrassCurve.VariableChange ℚ)
    (h : mordell k = C • mordell k') : ∃ u : ℚ, k = u ^ 6 * k' := by
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.a₃ h
  have h6 := congrArg WeierstrassCurve.a₆ h
  rw [WeierstrassCurve.variableChange_a₁] at h1
  rw [WeierstrassCurve.variableChange_a₂] at h2
  rw [WeierstrassCurve.variableChange_a₃] at h3
  rw [WeierstrassCurve.variableChange_a₆] at h6
  simp only [mordell_a₁, mordell_a₂, mordell_a₃, mordell_a₄, mordell_a₆] at h1 h2 h3 h6
  have hs : C.s = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hu
    · linear_combination h / 2
  have hr : C.r = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h (pow_ne_zero 2 hu)
    · linear_combination h / 3 + C.s / 3 * hs
  have ht : C.t = 0 := by
    rcases mul_eq_zero.mp h3.symm with h | h
    · exact absurd h (pow_ne_zero 3 hu)
    · linear_combination h / 2
  refine ⟨((C.u⁻¹ : ℚˣ) : ℚ), ?_⟩
  rw [hr, ht] at h6
  linear_combination h6

lemma sixthPowerFree_eq {k k' : ℤ} (hk : SixthPowerFree k) (hk' : SixthPowerFree k')
    (h : ∃ u : ℚ, (k : ℚ) = u ^ 6 * k') : k = k' := by
  obtain ⟨u, hu⟩ := h
  have hn : (u.num : ℚ) = u * u.den := (Rat.mul_den_eq_num u).symm
  have hq : (k : ℚ) * (u.den : ℚ) ^ 6 = (u.num : ℚ) ^ 6 * k' := by
    rw [hn, hu]; ring
  have hz : k * (u.den : ℤ) ^ 6 = u.num ^ 6 * k' := by exact_mod_cast hq
  have hcop : IsCoprime u.num (u.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact u.reduced
  have hc6 : IsCoprime ((u.den : ℤ) ^ 6) (u.num ^ 6) := hcop.symm.pow
  have hdvd : (u.den : ℤ) ^ 6 ∣ u.num ^ 6 * k' := Dvd.intro k (by linear_combination hz)
  have hd : (u.den : ℤ) ^ 6 ∣ k' := hc6.dvd_of_dvd_mul_left hdvd
  have hc6' : IsCoprime (u.num ^ 6) ((u.den : ℤ) ^ 6) := hcop.pow
  have hdvd' : u.num ^ 6 ∣ k * (u.den : ℤ) ^ 6 := Dvd.intro k' hz.symm
  have hn6 : u.num ^ 6 ∣ k := hc6'.dvd_of_dvd_mul_right hdvd'
  have hd1 : (u.den : ℤ) ^ 6 = 1 := by
    rcases Int.isUnit_iff.mp (hk' _ hd) with h | h <;> rw [h] <;> norm_num
  have hn1 : u.num ^ 6 = 1 := by
    rcases Int.isUnit_iff.mp (hk _ hn6) with h | h <;> rw [h] <;> norm_num
  rw [hd1, hn1] at hz
  linarith

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  have hsub : {k : ℤ | k ≠ 0 ∧ SixthPowerFree k ∧ (21 : Cardinal) < mwRank (mordell (k : ℚ))}
      ⊆ ⋃ E ∈ (S : Set (WeierstrassCurve ℚ)),
        {k : ℤ | SixthPowerFree k ∧
          ∃ C : WeierstrassCurve.VariableChange ℚ, mordell (k : ℚ) = C • E} := by
    rintro k ⟨hk, hsf, hr⟩
    obtain ⟨E, hE, C, hC⟩ :=
      hS (mordell (k : ℚ)) (mordell_isElliptic _ (Int.cast_ne_zero.mpr hk)) hr
    refine Set.mem_biUnion (Finset.mem_coe.mpr hE) ?_
    show SixthPowerFree k ∧
      ∃ C : WeierstrassCurve.VariableChange ℚ, mordell (k : ℚ) = C • E
    exact ⟨hsf, C, hC⟩
  refine Set.Finite.subset (Set.Finite.biUnion S.finite_toSet fun E _ => ?_) hsub
  apply Set.Subsingleton.finite
  rintro k ⟨hk, C, hC⟩ k' ⟨hk', C', hC'⟩
  apply sixthPowerFree_eq hk hk'
  exact mordell_eq_smul (C * C'⁻¹) (by rw [hC, hC', smul_smul, inv_mul_cancel_right])
