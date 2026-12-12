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
/-- The Mordell curve `y^2 = x^3 + d` over `ℚ`. -/
def mordell (d : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, (d : ℚ)⟩

/-- `d` is sixth-power-free: the only integers whose sixth power divides `d` are units. -/
def SixthPowerFree (d : ℤ) : Prop := ∀ n : ℤ, n ^ 6 ∣ d → IsUnit n

/-- Only finitely many sixth-power-free `d` give a Mordell curve of rank greater than 21. -/
def Result : Prop :=
  {d : ℤ | SixthPowerFree d ∧ (21 : Cardinal) < mwRank (mordell d)}.Finite

-- @@ Proof
lemma c6_mordell (d : ℤ) : (mordell d).c₆ = -864 * (d : ℚ) := by
  simp only [mordell, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆] <;> ring

lemma Δ_mordell (d : ℤ) : (mordell d).Δ = -432 * (d : ℚ) ^ 2 := by
  simp only [mordell, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

lemma SixthPowerFree.ne_zero' {d : ℤ} (hd : SixthPowerFree d) : d ≠ 0 := by
  rintro rfl
  have h2 := hd 2 (dvd_zero _)
  rcases Int.isUnit_iff.mp h2 with h | h <;> norm_num at h

lemma mordell_isElliptic {d : ℤ} (hd : SixthPowerFree d) : (mordell d).IsElliptic := by
  refine ⟨?_⟩
  rw [Δ_mordell, isUnit_iff_ne_zero]
  have h0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne_zero'
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ h0)

lemma key {d d' : ℤ} (hd : SixthPowerFree d) (hd' : SixthPowerFree d') {a b : ℚ}
    (_ha : a ≠ 0) (hb : b ≠ 0) (h : (d : ℚ) * a ^ 6 = d' * b ^ 6) : d = d' := by
  have hb6 : b ^ 6 ≠ 0 := pow_ne_zero _ hb
  obtain ⟨q, hq_def⟩ : ∃ q : ℚ, q = a / b := ⟨_, rfl⟩
  have hq : (d : ℚ) * q ^ 6 = d' := by
    rw [hq_def, div_pow, ← mul_div_assoc, div_eq_iff hb6, h]
  have hZQ : (d : ℚ) * (q.num : ℚ) ^ 6 = (d' : ℚ) * ((q.den : ℤ) : ℚ) ^ 6 := by
    rw [← Rat.mul_den_eq_num q]
    push_cast
    linear_combination ((q.den : ℚ)) ^ 6 * hq
  have hZ : d * q.num ^ 6 = d' * (q.den : ℤ) ^ 6 := by exact_mod_cast hZQ
  have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  have hc : IsCoprime (q.num ^ 6) ((q.den : ℤ) ^ 6) := hcop.pow
  have h1 : q.num ^ 6 ∣ d' := hc.dvd_of_dvd_mul_right ⟨d, by rw [← hZ]; ring⟩
  have h2 : (q.den : ℤ) ^ 6 ∣ d := hc.symm.dvd_of_dvd_mul_right ⟨d', by rw [hZ]; ring⟩
  have hn := hd' _ h1
  have hm := hd _ h2
  have hn1 : q.num ^ 6 = 1 := by
    rcases Int.isUnit_iff.mp hn with h | h <;> rw [h] <;> norm_num
  have hm1 : (q.den : ℤ) ^ 6 = 1 := by
    rcases Int.isUnit_iff.mp hm with h | h <;> rw [h] <;> norm_num
  rw [hn1, hm1] at hZ
  simpa using hZ

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  have hsub : {d : ℤ | SixthPowerFree d ∧ (21 : Cardinal) < mwRank (mordell d)} ⊆
      ⋃ E ∈ (↑S : Set (WeierstrassCurve ℚ)),
        {d : ℤ | SixthPowerFree d ∧
          ∃ C : WeierstrassCurve.VariableChange ℚ, mordell d = C • E} := by
    rintro d ⟨hd, hr⟩
    obtain ⟨E, hE, C, hC⟩ := hS (mordell d) (mordell_isElliptic hd) hr
    exact Set.mem_biUnion (Finset.mem_coe.mpr hE) ⟨hd, C, hC⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion S.finite_toSet ?_
  intro E _
  apply Set.Subsingleton.finite
  rintro d ⟨hd, C, hC⟩ d' ⟨hd', C', hC'⟩
  have e1 : -864 * (d : ℚ) = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6 * E.c₆ := by
    rw [← c6_mordell d, hC, WeierstrassCurve.variableChange_c₆]
    all_goals push_cast
    all_goals ring_nf
  have e2 : -864 * (d' : ℚ) = ((C'.u⁻¹ : ℚˣ) : ℚ) ^ 6 * E.c₆ := by
    rw [← c6_mordell d', hC', WeierstrassCurve.variableChange_c₆]
    all_goals push_cast
    all_goals ring_nf
  exact key hd hd' (a := ((C'.u⁻¹ : ℚˣ) : ℚ)) (b := ((C.u⁻¹ : ℚˣ) : ℚ))
    (Units.ne_zero _) (Units.ne_zero _)
    (by linear_combination (-(1 : ℚ) / 864 * ((C'.u⁻¹ : ℚˣ) : ℚ) ^ 6) * e1
          + ((1 : ℚ) / 864 * ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6) * e2)
