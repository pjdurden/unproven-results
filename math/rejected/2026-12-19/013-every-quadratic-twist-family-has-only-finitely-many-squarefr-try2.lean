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
/-- The quadratic twist `y² = x³ + a d² x + b d³` of the curve `y² = x³ + a x + b` by `d`. -/
def twist (a b d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a * d ^ 2, a₆ := b * d ^ 3 }

/-- For every elliptic curve `y² = x³ + a x + b` over `ℚ`, only finitely many squarefree
integers `d` give a quadratic twist of rank greater than 21. -/
def Result : Prop :=
  ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    {d : ℤ | Squarefree d ∧ (21 : Cardinal) < mwRank (twist a b d)}.Finite

-- @@ Proof
lemma twist_isElliptic {a b d : ℚ} (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hd : d ≠ 0) :
    (twist a b d).IsElliptic := by
  have hΔ : (twist a b d).Δ = -16 * d ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [twist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hu : IsUnit (twist a b d).Δ := by
    rw [hΔ]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) hab)
  first
  | exact ⟨hu⟩
  | exact hu
  | exact (WeierstrassCurve.isElliptic_iff _).mpr hu

lemma twist_smul {a b d e : ℚ} (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (C : WeierstrassCurve.VariableChange ℚ) (h : twist a b d = C • twist a b e) :
    ∃ v : ℚ, d = e * v ^ 2 ∨ d = -(e * v ^ 2) := by
  have hw : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have h1 : (0:ℚ) = ((C.u⁻¹ : ℚˣ) : ℚ) * (0 + 2 * C.s) := by
    first
    | exact congrArg WeierstrassCurve.a₁ h
    | (have h' := congrArg WeierstrassCurve.a₁ h
       simp [twist] at h' ⊢
       linear_combination h')
  have h2 : (0:ℚ) = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (0 - C.s * 0 + 3 * C.r - C.s ^ 2) := by
    first
    | exact congrArg WeierstrassCurve.a₂ h
    | (have h' := congrArg WeierstrassCurve.a₂ h
       simp [twist] at h' ⊢
       linear_combination h')
  have h3 : (0:ℚ) = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 3 * (0 + C.r * 0 + 2 * C.t) := by
    first
    | exact congrArg WeierstrassCurve.a₃ h
    | (have h' := congrArg WeierstrassCurve.a₃ h
       simp [twist] at h' ⊢
       linear_combination h')
  have h4 : a * d ^ 2 = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (a * e ^ 2 - C.s * 0 + 2 * C.r * 0
      - (C.t + C.r * C.s) * 0 + 3 * C.r ^ 2 - 2 * C.s * C.t) := by
    first
    | exact congrArg WeierstrassCurve.a₄ h
    | (have h' := congrArg WeierstrassCurve.a₄ h
       simp [twist] at h' ⊢
       linear_combination h')
  have h6 : b * d ^ 3 = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6 * (b * e ^ 3 + C.r * (a * e ^ 2) + C.r ^ 2 * 0
      + C.r ^ 3 - C.t * 0 - C.t ^ 2 - C.r * C.t * 0) := by
    first
    | exact congrArg WeierstrassCurve.a₆ h
    | (have h' := congrArg WeierstrassCurve.a₆ h
       simp [twist] at h' ⊢
       linear_combination h')
  have hs : C.s = 0 := by
    have := (mul_eq_zero.mp h1.symm).resolve_left hw
    linear_combination this / 2
  have hr : C.r = 0 := by
    have := (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero 2 hw)
    linear_combination this / 3 + C.s / 3 * hs
  have ht : C.t = 0 := by
    have := (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero 3 hw)
    linear_combination this / 2
  rw [hs, hr, ht] at h4
  rw [hr, ht] at h6
  obtain ⟨w, hw'⟩ : ∃ w : ℚ, w = ((C.u⁻¹ : ℚˣ) : ℚ) := ⟨_, rfl⟩
  rw [← hw'] at h4 h6
  have hA : a * d ^ 2 = a * (e * w ^ 2) ^ 2 := by linear_combination h4
  have hB : b * d ^ 3 = b * (e * w ^ 2) ^ 3 := by linear_combination h6
  refine ⟨w, ?_⟩
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      rintro rfl
      apply hab
      rw [hb]
      norm_num
    have hsq := mul_left_cancel₀ ha hA
    have hf : (d - e * w ^ 2) * (d + e * w ^ 2) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hf with h' | h'
    · left; linarith
    · right; linarith
  · have hcube := mul_left_cancel₀ hb hB
    left
    have key : (d - e * w ^ 2) * ((d - e * w ^ 2) ^ 2 + 3 * (d + e * w ^ 2) ^ 2) = 0 := by
      linear_combination 4 * hcube
    rcases mul_eq_zero.mp key with h' | h'
    · linarith
    · have h'' : (d - e * w ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (d - e * w ^ 2), sq_nonneg (d + e * w ^ 2)]
      have h0 : d - e * w ^ 2 = 0 := by
        first
        | exact (pow_eq_zero_iff two_ne_zero).mp h''
        | exact pow_eq_zero h''
      linarith

lemma unit_of_sq_dvd {n p q : ℤ} (hn : Squarefree n) (hpq : IsCoprime p q)
    (h : p ^ 2 ∣ n * q ^ 2) : IsUnit p := by
  have h2 : p ^ 2 ∣ n := (IsCoprime.pow hpq).dvd_of_dvd_mul_right h
  exact hn p (by rw [← sq]; exact h2)

lemma sqfree_eq {d e : ℤ} (hd : Squarefree d) (he : Squarefree e) (v : ℚ)
    (h : (d : ℚ) = e * v ^ 2 ∨ (d : ℚ) = -(e * v ^ 2)) : d = e ∨ d = -e := by
  have hk : v * (v.den : ℚ) = v.num := by
    first
    | exact Rat.mul_den_eq_num v
    | (rw [mul_comm]; exact Rat.den_mul_eq_num v)
  have hcop : IsCoprime v.num (v.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    first
    | exact v.reduced
    | simpa [Int.gcd] using v.reduced
    | (rw [Int.gcd_eq_natAbs]; simpa using v.reduced)
  have hZ : d * (v.den : ℤ) ^ 2 = e * v.num ^ 2 ∨ d * (v.den : ℤ) ^ 2 = -(e * v.num ^ 2) := by
    rcases h with h | h
    · left
      have hq : (d : ℚ) * (v.den : ℚ) ^ 2 = e * (v.num : ℚ) ^ 2 := by
        linear_combination (v.den : ℚ) ^ 2 * h + (e : ℚ) * (v * v.den + v.num) * hk
      exact_mod_cast hq
    · right
      have hq : (d : ℚ) * (v.den : ℚ) ^ 2 = -(e * (v.num : ℚ) ^ 2) := by
        linear_combination (v.den : ℚ) ^ 2 * h - (e : ℚ) * (v * v.den + v.num) * hk
      exact_mod_cast hq
  have h1 : v.num ^ 2 ∣ d * (v.den : ℤ) ^ 2 := by
    rcases hZ with h | h
    · rw [h]; exact dvd_mul_left _ _
    · rw [h]; exact dvd_neg.mpr (dvd_mul_left _ _)
  have h2 : (v.den : ℤ) ^ 2 ∣ e * v.num ^ 2 := by
    rcases hZ with h | h
    · rw [← h]; exact dvd_mul_left _ _
    · have h' : e * v.num ^ 2 = -(d * (v.den : ℤ) ^ 2) := by linarith
      rw [h']; exact dvd_neg.mpr (dvd_mul_left _ _)
  have hp := unit_of_sq_dvd hd hcop h1
  have hq := unit_of_sq_dvd he hcop.symm h2
  have hp2 : v.num ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hp with h | h <;> rw [h] <;> norm_num
  have hq2 : (v.den : ℤ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hq with h | h <;> rw [h] <;> norm_num
  rcases hZ with h | h
  · left; rw [hp2, hq2] at h; simpa using h
  · right; rw [hp2, hq2] at h; simpa using h

/-- Squarefree `d` whose twist is isomorphic to a given curve `E`. -/
def twistReps (a b : ℚ) (E : WeierstrassCurve ℚ) : Set ℤ :=
  {d | Squarefree d ∧ ∃ C : WeierstrassCurve.VariableChange ℚ, twist a b d = C • E}

lemma mem_twistReps {a b : ℚ} {E : WeierstrassCurve ℚ} {d : ℤ} :
    d ∈ twistReps a b E ↔
      Squarefree d ∧ ∃ C : WeierstrassCurve.VariableChange ℚ, twist a b d = C • E :=
  Iff.rfl

lemma twistReps_finite {a b : ℚ} (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (E : WeierstrassCurve ℚ) : (twistReps a b E).Finite := by
  by_cases hne : ∃ d0, d0 ∈ twistReps a b E
  · obtain ⟨d0, hmem⟩ := hne
    obtain ⟨hd0, C0, hC0⟩ := mem_twistReps.mp hmem
    refine (Set.toFinite ({d0, -d0} : Set ℤ)).subset ?_
    intro d hd
    obtain ⟨hd', C, hC⟩ := mem_twistReps.mp hd
    have hE : E = C0⁻¹ • twist a b d0 := by
      first
      | exact eq_inv_smul_iff.mpr hC0.symm
      | (rw [hC0, inv_smul_smul])
    have h' : twist a b d = (C * C0⁻¹) • twist a b d0 := by
      rw [hC, hE, smul_smul]
    obtain ⟨v, hv⟩ := twist_smul hab _ h'
    rcases sqfree_eq hd' hd0 v hv with h | h
    · rw [h]; simp
    · rw [h]; simp
  · exact Set.finite_empty.subset (fun d hd => (hne ⟨d, hd⟩).elim)

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩ a b hab
  have hsub : {d : ℤ | Squarefree d ∧ (21 : Cardinal) < mwRank (twist a b d)} ⊆
      ⋃ E ∈ (S : Set (WeierstrassCurve ℚ)), twistReps a b E := by
    rintro d ⟨hd, hr⟩
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne_zero
    obtain ⟨E, hE, C, hC⟩ := hS _ (twist_isElliptic hab hd0) hr
    exact Set.mem_biUnion (Finset.mem_coe.mpr hE) (mem_twistReps.mpr ⟨hd, C, hC⟩)
  exact (S.finite_toSet.biUnion (fun E _ => twistReps_finite hab E)).subset hsub
