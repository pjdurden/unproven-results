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
/-- The curve `y² = x³ - n² x`; for a prime `n` it is the congruent number curve of `n`. -/
def congruentCurve (n : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -n ^ 2, a₆ := 0 }

/-- Only finitely many primes `p` have a congruent number curve `y² = x³ - p² x`
of Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (congruentCurve (p : ℚ))}.Finite

-- @@ Proof
lemma congruentCurve_Δ (n : ℚ) : (congruentCurve n).Δ = 64 * n ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, congruentCurve]
  ring

lemma congruentCurve_isElliptic {n : ℚ} (hn : n ≠ 0) : (congruentCurve n).IsElliptic :=
  ⟨by
    rw [congruentCurve_Δ]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))⟩

lemma congruentCurve_iso {p q : ℚ} (hp : 0 < p) (hq : 0 < q)
    (C : WeierstrassCurve.VariableChange ℚ)
    (h : congruentCurve p = C • congruentCurve q) : ∃ v : ℚ, p = v ^ 2 * q := by
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h4 := congrArg WeierstrassCurve.a₄ h
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₄, congruentCurve] at h1 h2 h4
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hv
  have hv0 : v ≠ 0 := by rw [hv]; exact Units.ne_zero _
  have hs' : v * C.s = 0 := by linear_combination (-1 / 2 : ℚ) * h1
  have hs : C.s = 0 := (mul_eq_zero.mp hs').resolve_left hv0
  rw [hs] at h2 h4
  have hr' : v ^ 2 * C.r = 0 := by linear_combination (-1 / 3 : ℚ) * h2
  have hr : C.r = 0 := (mul_eq_zero.mp hr').resolve_left (pow_ne_zero _ hv0)
  rw [hr] at h4
  have hp2 : p ^ 2 = v ^ 4 * q ^ 2 := by linear_combination -h4
  have hfac : (p - v ^ 2 * q) * (p + v ^ 2 * q) = 0 := by linear_combination hp2
  have hpos : 0 < p + v ^ 2 * q := by
    have := mul_nonneg (sq_nonneg v) hq.le
    linarith
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact ⟨v, by linarith⟩
  · linarith

lemma prime_eq_of_sq_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {v : ℚ}
    (h : (p : ℚ) = v ^ 2 * q) : p = q := by
  have hsq : IsSquare (((p * q : ℕ)) : ℚ) := ⟨v * q, by push_cast; rw [h]; ring⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_natCast_iff.mp hsq
  have hdvd : p ∣ k * k := ⟨q, hk.symm⟩
  have hpk : p ∣ k := by
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h' | h' <;> exact h'
  obtain ⟨j, rfl⟩ := hpk
  have hq' : q = p * (j * j) :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hk]; ring)
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨j * j, hq'⟩

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  unfold Result
  set T := {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (congruentCurve (p : ℚ))} with hT
  have key : ∀ p : ℕ, p ∈ T → ∃ E ∈ S, ∃ C : WeierstrassCurve.VariableChange ℚ,
      congruentCurve (p : ℚ) = C • E := fun p hp =>
    hS _ (congruentCurve_isElliptic (Nat.cast_ne_zero.mpr hp.1.ne_zero)) hp.2
  choose f hf using key
  have hfin : Finite T := by
    refine Finite.of_injective
      (fun x : T => (⟨f x.1 x.2, (hf x.1 x.2).1⟩ : S)) ?_
    rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    have hpq' : f p hp = f q hq := congrArg Subtype.val hpq
    obtain ⟨C, hC⟩ := (hf p hp).2
    obtain ⟨D, hD⟩ := (hf q hq).2
    have hiso : congruentCurve (p : ℚ) = (C * D⁻¹) • congruentCurve (q : ℚ) := by
      rw [hC, hD, smul_smul, inv_mul_cancel_right, hpq']
    obtain ⟨v, hv⟩ := congruentCurve_iso (Nat.cast_pos.mpr hp.1.pos)
      (Nat.cast_pos.mpr hq.1.pos) _ hiso
    exact Subtype.ext (prime_eq_of_sq_ratio hp.1 hq.1 hv)
  exact Set.finite_coe_iff.mp hfin
