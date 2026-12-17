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
/-- The quadratic twist by `d` of the short Weierstrass curve `y² = x³ + a x + b`. -/
def twist (a b : ℚ) (d : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a * (d : ℚ) ^ 2
  a₆ := b * (d : ℚ) ^ 3

/-- In every quadratic twist family of an elliptic curve over `ℚ`, only finitely many
squarefree twists have Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    Set.Finite {d : ℤ | Squarefree d ∧ (21 : Cardinal) < mwRank (twist a b d)}

-- @@ Proof
lemma twist_c₄ (a b : ℚ) (d : ℤ) : (twist a b d).c₄ = -48 * a * (d : ℚ) ^ 2 := by
  simp only [twist, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma twist_c₆ (a b : ℚ) (d : ℤ) : (twist a b d).c₆ = -864 * b * (d : ℚ) ^ 3 := by
  simp only [twist, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

lemma twist_Δ (a b : ℚ) (d : ℤ) :
    (twist a b d).Δ = -16 * (d : ℚ) ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [twist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma twist_isElliptic {a b : ℚ} {d : ℤ} (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hd : d ≠ 0) :
    (twist a b d).IsElliptic := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  refine ⟨?_⟩
  rw [twist_Δ]
  exact isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd')) hab)

lemma cube_inj {x y : ℚ} (h : x ^ 3 = y ^ 3) : x = y := by
  have h2 : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linear_combination h3
  · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    have hx' : x = 0 := (pow_eq_zero_iff two_ne_zero).mp hx
    have hy' : y = 0 := (pow_eq_zero_iff two_ne_zero).mp hy
    rw [hx', hy']

lemma sq_cases {X Y : ℚ} (h : X ^ 2 = Y ^ 2) : X = Y ∨ X = -Y := by
  have h2 : (X - Y) * (X + Y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; linear_combination h3
  · right; linear_combination h3

lemma sqf_eq {d e A B : ℤ} (hd : Squarefree d) (he : Squarefree e) (hA : A ≠ 0)
    (h : d * A ^ 2 = e * B ^ 2) : d = e := by
  obtain ⟨g, a, b, hg, hab, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left B hA)
  have hg' : ((g : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hg.ne')
  have h' : d * a ^ 2 = e * b ^ 2 := by
    apply mul_right_cancel₀ hg'
    linear_combination h
  have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
  have ha : IsUnit a := by
    have h1 : a ^ 2 ∣ e * b ^ 2 := ⟨d, by linear_combination (-1 : ℤ) * h'⟩
    have h2 : a ^ 2 ∣ e := (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right h1
    exact he a (by rw [← sq]; exact h2)
  have hb : IsUnit b := by
    have h1 : b ^ 2 ∣ d * a ^ 2 := ⟨e, by linear_combination h'⟩
    have h2 : b ^ 2 ∣ d := (hcop.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right h1
    exact hd b (by rw [← sq]; exact h2)
  have ha2 : a ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp ha with h | h <;> rw [h] <;> norm_num
  have hb2 : b ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hb with h | h <;> rw [h] <;> norm_num
  rw [ha2, hb2] at h'
  simpa using h'

lemma sqf_rat {d e : ℤ} (hd : Squarefree d) (he : Squarefree e) {x y : ℚ} (hx : x ≠ 0)
    (h : (d : ℚ) * x ^ 2 = e * y ^ 2) : d = e := by
  have h1 := Rat.mul_den_eq_num x
  have h2 := Rat.mul_den_eq_num y
  have h3 : (d : ℚ) * ((x.num : ℚ) * (y.den : ℚ)) ^ 2
      = (e : ℚ) * ((y.num : ℚ) * (x.den : ℚ)) ^ 2 := by
    rw [← h1, ← h2]
    linear_combination ((x.den : ℚ) * y.den) ^ 2 * h
  exact sqf_eq (A := x.num * (y.den : ℤ)) (B := y.num * (x.den : ℤ)) hd he
    (mul_ne_zero (Rat.num_ne_zero.mpr hx) (by exact_mod_cast y.den_nz))
    (by exact_mod_cast h3)

lemma key {a b e4 e6 u u' : ℚ} {d d' : ℤ} (hd : Squarefree d) (hd' : Squarefree d')
    (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h4 : -48 * a * (d : ℚ) ^ 2 = u ^ 4 * e4) (h6 : -864 * b * (d : ℚ) ^ 3 = u ^ 6 * e6)
    (h4' : -48 * a * (d' : ℚ) ^ 2 = u' ^ 4 * e4) (h6' : -864 * b * (d' : ℚ) ^ 3 = u' ^ 6 * e6) :
    d = d' ∨ d = -d' := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb0; apply hab; rw [ha, hb0]; ring
    have h1 : b * ((d : ℚ) * u' ^ 2) ^ 3 = b * ((d' : ℚ) * u ^ 2) ^ 3 := by
      linear_combination (-1 / 864 : ℚ) * u' ^ 6 * h6 + (1 / 864 : ℚ) * u ^ 6 * h6'
    have h2 := cube_inj (mul_left_cancel₀ hb h1)
    left
    exact sqf_rat hd hd' hu' h2
  · have h1 : a * ((d : ℚ) * u' ^ 2) ^ 2 = a * ((d' : ℚ) * u ^ 2) ^ 2 := by
      linear_combination (-1 / 48 : ℚ) * u' ^ 4 * h4 + (1 / 48 : ℚ) * u ^ 4 * h4'
    rcases sq_cases (mul_left_cancel₀ ha h1) with h2 | h2
    · left
      exact sqf_rat hd hd' hu' h2
    · right
      have hneg : Squarefree (-d') := fun x hx => hd' x (dvd_neg.mp hx)
      have h3 : (d : ℚ) * u' ^ 2 = ((-d' : ℤ) : ℚ) * u ^ 2 := by
        push_cast
        linear_combination h2
      exact sqf_rat (x := u') (y := u) hd hneg hu' h3

lemma twist_iso_eq {a b : ℚ} {d d' : ℤ} (hd : Squarefree d) (hd' : Squarefree d')
    (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {E : WeierstrassCurve ℚ}
    {C C' : WeierstrassCurve.VariableChange ℚ}
    (hC : twist a b d = C • E) (hC' : twist a b d' = C' • E) : d = d' ∨ d = -d' := by
  have h4 := congrArg WeierstrassCurve.c₄ hC
  have h6 := congrArg WeierstrassCurve.c₆ hC
  have h4' := congrArg WeierstrassCurve.c₄ hC'
  have h6' := congrArg WeierstrassCurve.c₆ hC'
  rw [twist_c₄, WeierstrassCurve.variableChange_c₄] at h4 h4'
  rw [twist_c₆, WeierstrassCurve.variableChange_c₆] at h6 h6'
  exact key hd hd' hab (by simp) (by simp) h4 h6 h4' h6'

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩ a b hab
  have key2 : ∀ E ∈ (S : Set (WeierstrassCurve ℚ)),
      Set.Finite {d : ℤ | Squarefree d ∧
        ∃ C : WeierstrassCurve.VariableChange ℚ, twist a b d = C • E} := by
    intro E _
    by_cases hne : ∃ d0, d0 ∈ {d : ℤ | Squarefree d ∧
        ∃ C : WeierstrassCurve.VariableChange ℚ, twist a b d = C • E}
    · obtain ⟨d0, hd0, C0, hC0⟩ := hne
      apply Set.Finite.subset (Set.toFinite ({d0, -d0} : Set ℤ))
      rintro d ⟨hd, C, hC⟩
      rcases twist_iso_eq hd hd0 hab hC hC0 with h | h
      · simp [h]
      · simp [h]
    · apply Set.Finite.subset Set.finite_empty
      intro d hd
      exact (hne ⟨d, hd⟩).elim
  apply Set.Finite.subset (Set.Finite.biUnion S.finite_toSet
    (t := fun E => {d : ℤ | Squarefree d ∧
      ∃ C : WeierstrassCurve.VariableChange ℚ, twist a b d = C • E}) key2)
  rintro d ⟨hd, hr⟩
  have hell : (twist a b d).IsElliptic := twist_isElliptic hab hd.ne_zero
  obtain ⟨E, hE, C, hC⟩ := hS _ hell hr
  exact Set.mem_biUnion (Finset.mem_coe.mpr hE) ⟨hd, C, hC⟩
