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
/-- The short Weierstrass curve `y^2 = x^3 + A x + B` over `ℚ`. -/
def shortW (A B : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

/-- There is a single constant `N` such that every elliptic curve `y^2 = x^3 + A x + B`
over `ℚ` has at most `N` prime quadratic twists `y^2 = x^3 + p^2 A x + p^3 B`
of Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ A B : ℚ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧
        (21 : Cardinal) < mwRank (shortW ((p : ℚ) ^ 2 * A) ((p : ℚ) ^ 3 * B))) →
      T.card ≤ N

-- @@ Proof
lemma c4_short (A B : ℚ) : (shortW A B).c₄ = -48 * A := by
  norm_num [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

lemma c6_short (A B : ℚ) : (shortW A B).c₆ = -864 * B := by
  norm_num [shortW, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆] <;> ring

lemma delta_short (A B : ℚ) : (shortW A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  norm_num [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

lemma vc_c4 (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    (C • W).c₄ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * W.c₄ := by
  rw [WeierstrassCurve.variableChange_c₄]

lemma vc_c6 (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    (C • W).c₆ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6 * W.c₆ := by
  rw [WeierstrassCurve.variableChange_c₆]

lemma twist_elliptic {A B : ℚ} (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {p : ℕ} (hp : p.Prime) :
    (shortW ((p : ℚ) ^ 2 * A) ((p : ℚ) ^ 3 * B)).IsElliptic := by
  refine ⟨?_⟩
  rw [delta_short]
  have e : 4 * ((p : ℚ) ^ 2 * A) ^ 3 + 27 * ((p : ℚ) ^ 3 * B) ^ 2
      = (p : ℚ) ^ 6 * (4 * A ^ 3 + 27 * B ^ 2) := by ring
  rw [e]
  apply isUnit_iff_ne_zero.mpr
  exact mul_ne_zero (by norm_num)
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) hAB)

lemma pos_eq_of_sq {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b := by
  have h' : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact sub_eq_zero.mp h1
  · exfalso; linarith

lemma pos_eq_of_cube {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 3 = b ^ 3) : a = b := by
  have h' : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact sub_eq_zero.mp h1
  · exfalso; nlinarith [mul_pos ha hb, mul_pos ha ha, mul_pos hb hb]

lemma key {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {v : ℚ} (hv : v ≠ 0)
    (h : (p : ℚ) = v ^ 2 * q) : p = q := by
  by_contra hne
  have := Fact.mk hp
  have := Fact.mk hq
  have h1 : padicValRat p (p : ℚ) = 1 := padicValRat.self hp.one_lt
  have h2 : padicValRat p (v ^ 2 * (q : ℚ)) = 2 * padicValRat p v := by
    rw [pow_two, padicValRat.mul (mul_ne_zero hv hv) (Nat.cast_ne_zero.mpr hq.ne_zero),
      padicValRat.mul hv hv, padicValRat.of_nat, padicValNat_primes hne]
    push_cast
    ring
  rw [h, h2] at h1
  omega

lemma twist_inj {A B : ℚ} (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (C : WeierstrassCurve.VariableChange ℚ)
    (h : shortW ((p : ℚ) ^ 2 * A) ((p : ℚ) ^ 3 * B)
      = C • shortW ((q : ℚ) ^ 2 * A) ((q : ℚ) ^ 3 * B)) : p = q := by
  have h4 := congrArg WeierstrassCurve.c₄ h
  have h6 := congrArg WeierstrassCurve.c₆ h
  rw [vc_c4, c4_short, c4_short] at h4
  rw [vc_c6, c6_short, c6_short] at h6
  have hv0 : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  generalize ((C.u⁻¹ : ℚˣ) : ℚ) = v at h4 h6 hv0
  have hqpos : (0 : ℚ) < q := Nat.cast_pos.mpr hq.pos
  have hppos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hv2 : 0 < v ^ 2 := lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 hv0))
  have hb : 0 < v ^ 2 * (q : ℚ) := mul_pos hv2 hqpos
  have hab : (p : ℚ) = v ^ 2 * q := by
    by_cases hB : B = 0
    · have hA : A ≠ 0 := by
        intro hA0
        apply hAB
        rw [hA0, hB]; norm_num
      have e : ((p : ℚ) ^ 2 - (v ^ 2 * q) ^ 2) * A = 0 := by
        linear_combination (-1 / 48 : ℚ) * h4
      have e' := (mul_eq_zero.mp e).resolve_right hA
      exact pos_eq_of_sq hppos hb (by linear_combination e')
    · have e : ((p : ℚ) ^ 3 - (v ^ 2 * q) ^ 3) * B = 0 := by
        linear_combination (-1 / 864 : ℚ) * h6
      have e' := (mul_eq_zero.mp e).resolve_right hB
      exact pos_eq_of_cube hppos hb (by linear_combination e')
  exact key hp hq hv0 hab

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  refine ⟨S.card, fun A B hAB T hT => ?_⟩
  have hex : ∀ p ∈ T, ∃ E ∈ S, ∃ C : WeierstrassCurve.VariableChange ℚ,
      shortW ((p : ℚ) ^ 2 * A) ((p : ℚ) ^ 3 * B) = C • E := by
    intro p hp
    obtain ⟨hpr, hr⟩ := hT p hp
    exact hS _ (twist_elliptic hAB hpr) hr
  haveI : Nonempty (WeierstrassCurve ℚ) := ⟨⟨0, 0, 0, 0, 0⟩⟩
  haveI : Nonempty (WeierstrassCurve.VariableChange ℚ) := ⟨1⟩
  choose! f hfS C hC using hex
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    exact hfS p hp
  · intro p hp q hq hpq
    have e1 := hC p hp
    have e2 := hC q hq
    rw [hpq] at e1
    have e3 : shortW ((p : ℚ) ^ 2 * A) ((p : ℚ) ^ 3 * B)
        = (C p * (C q)⁻¹) • shortW ((q : ℚ) ^ 2 * A) ((q : ℚ) ^ 3 * B) := by
      rw [e2, smul_smul, inv_mul_cancel_right, e1]
    exact twist_inj hAB (hT p hp).1 (hT q hq).1 _ e3
