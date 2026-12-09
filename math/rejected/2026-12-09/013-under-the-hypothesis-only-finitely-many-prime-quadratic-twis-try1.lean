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
/-- The short Weierstrass curve `y^2 = x^3 + a x + b` over `ℚ`. -/
def shortCurve (a b : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- For every elliptic curve `y^2 = x^3 + a x + b`, only finitely many primes `p` give a
quadratic twist `y^2 = x^3 + a p^2 x + b p^3` of rank greater than 21. -/
def Result : Prop :=
  ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (shortCurve (a * p ^ 2) (b * p ^ 3))}.Finite

-- @@ Proof
def badPrimes (a b : ℚ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (shortCurve (a * p ^ 2) (b * p ^ 3))}

lemma mem_bad (a b : ℚ) (p : ℕ) :
    p ∈ badPrimes a b ↔ p.Prime ∧ (21 : Cardinal) < mwRank (shortCurve (a * p ^ 2) (b * p ^ 3)) :=
  Iff.rfl

lemma c4_short (a b : ℚ) : (shortCurve a b).c₄ = -48 * a := by
  simp only [shortCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

lemma c6_short (a b : ℚ) : (shortCurve a b).c₆ = -864 * b := by
  simp only [shortCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; ring

lemma delta_short (a b : ℚ) : (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

lemma twist_elliptic (a b : ℚ) (p : ℕ) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hp : p ≠ 0) :
    (shortCurve (a * p ^ 2) (b * p ^ 3)).IsElliptic := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hunit : IsUnit (shortCurve (a * p ^ 2) (b * p ^ 3)).Δ := by
    rw [delta_short, isUnit_iff_ne_zero]
    have h : -16 * (4 * (a * (p : ℚ) ^ 2) ^ 3 + 27 * (b * (p : ℚ) ^ 3) ^ 2)
        = -16 * (p : ℚ) ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hp')) hab
  exact ⟨hunit⟩

lemma vpow (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : x ≠ 0) (n : ℕ) :
    padicValRat p (x ^ n) = (n : ℤ) * padicValRat p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padicValRat.mul (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

lemma key (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (w : ℚ) (hw : w ≠ 0)
    (m : ℕ) (hm : m ≠ 0) : (p : ℚ) ^ m ≠ w ^ (2 * m) * (q : ℚ) ^ m := by
  have hfact : Fact p.Prime := Fact.mk hp
  intro h
  have h1 := congrArg (padicValRat p) h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hnd : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hvq : padicValRat p (q : ℚ) = 0 := by
    rw [padicValRat.of_nat]
    first
    | (simp [multiplicity_eq_zero_of_not_dvd hnd])
    | (simp [padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hnd))])
    | (norm_cast; exact padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hnd)))
    | (norm_cast; exact multiplicity_eq_zero_of_not_dvd hnd)
  have hself : padicValRat p (p : ℚ) = 1 := padicValRat.self hp.one_lt
  have e1 : padicValRat p ((p : ℚ) ^ m) = (m : ℤ) := by
    rw [vpow p _ hp0, hself]
    ring
  have e2 : padicValRat p (w ^ (2 * m) * (q : ℚ) ^ m) = 2 * (m : ℤ) * padicValRat p w := by
    rw [padicValRat.mul (pow_ne_zero _ hw) (pow_ne_zero _ hq0), vpow p _ hw, vpow p _ hq0, hvq]
    push_cast
    ring
  rw [e1, e2] at h1
  have h2 : (m : ℤ) * (1 - 2 * padicValRat p w) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact hm (by exact_mod_cast h)
  · omega

lemma no_iso_c4 (a : ℚ) (ha : a ≠ 0) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c d x : ℚ) (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : -48 * (a * (p : ℚ) ^ 2) = c ^ 4 * x) (h2 : -48 * (a * (q : ℚ) ^ 2) = d ^ 4 * x) :
    False := by
  have h3 : (-48 * a) * ((p : ℚ) ^ 2 * d ^ 4 - (q : ℚ) ^ 2 * c ^ 4) = 0 := by
    linear_combination d ^ 4 * h1 - c ^ 4 * h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact ha (by linarith)
  · exact key p q hp hq hpq (c / d) (div_ne_zero hc hd) 2 (by norm_num)
      (by
        rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hd)]
        linear_combination h)

lemma no_iso_c6 (b : ℚ) (hb : b ≠ 0) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c d x : ℚ) (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : -864 * (b * (p : ℚ) ^ 3) = c ^ 6 * x) (h2 : -864 * (b * (q : ℚ) ^ 3) = d ^ 6 * x) :
    False := by
  have h3 : (-864 * b) * ((p : ℚ) ^ 3 * d ^ 6 - (q : ℚ) ^ 3 * c ^ 6) = 0 := by
    linear_combination d ^ 6 * h1 - c ^ 6 * h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact hb (by linarith)
  · exact key p q hp hq hpq (c / d) (div_ne_zero hc hd) 3 (by norm_num)
      (by
        rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hd)]
        linear_combination h)

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩ a b hab
  change (badPrimes a b).Finite
  by_contra hfin
  have hinf : (badPrimes a b).Infinite := hfin
  have hex : ∀ p : ℕ, ∃ E : WeierstrassCurve ℚ, p ∈ badPrimes a b →
      E ∈ S ∧ ∃ C : WeierstrassCurve.VariableChange ℚ,
        shortCurve (a * p ^ 2) (b * p ^ 3) = C • E := by
    intro p
    by_cases hp : p ∈ badPrimes a b
    · have hp' := (mem_bad a b p).mp hp
      obtain ⟨E, hE, C, hC⟩ :=
        hS _ (twist_elliptic a b p hab hp'.1.ne_zero) hp'.2
      exact ⟨E, fun _ => ⟨hE, C, hC⟩⟩
    · exact ⟨shortCurve 0 0, fun h => absurd h hp⟩
  choose f hf using hex
  have hmaps : Set.MapsTo f (badPrimes a b) (S : Set (WeierstrassCurve ℚ)) :=
    fun p hp => Finset.mem_coe.mpr (hf p hp).1
  obtain ⟨p, hp, q, hq, hne, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo hmaps S.finite_toSet
  obtain ⟨-, C, hC⟩ := hf p hp
  obtain ⟨-, D, hD⟩ := hf q hq
  rw [heq] at hC
  have hp' : p.Prime := ((mem_bad a b p).mp hp).1
  have hq' : q.Prime := ((mem_bad a b q).mp hq).1
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      apply hab
      rw [ha]
      norm_num
    have h1 := congrArg WeierstrassCurve.c₆ hC
    have h2 := congrArg WeierstrassCurve.c₆ hD
    rw [WeierstrassCurve.variableChange_c₆, c6_short] at h1 h2
    exact no_iso_c6 b hb p q hp' hq' hne _ _ _ (Units.ne_zero _) (Units.ne_zero _) h1 h2
  · have h1 := congrArg WeierstrassCurve.c₄ hC
    have h2 := congrArg WeierstrassCurve.c₄ hD
    rw [WeierstrassCurve.variableChange_c₄, c4_short] at h1 h2
    exact no_iso_c4 a ha p q hp' hq' hne _ _ _ (Units.ne_zero _) (Units.ne_zero _) h1 h2
