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
/-- The Mordell curve `y² = x³ + k` over `ℚ`. -/
def mordell (k : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, k⟩

/-- Only finitely many primes `p` give a Mordell curve `y² = x³ + p` of rank greater than 21. -/
def Result : Prop :=
  Set.Finite {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (mordell (p : ℚ))}

-- @@ Proof
lemma mordell_Δ (k : ℚ) : (mordell k).Δ = -432 * k ^ 2 := by
  simp only [mordell, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma mordell_isElliptic {k : ℚ} (hk : k ≠ 0) : (mordell k).IsElliptic := by
  refine ⟨?_⟩
  rw [mordell_Δ]
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)).isUnit

lemma mordell_prime_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (C : WeierstrassCurve.VariableChange ℚ)
    (h : mordell (q : ℚ) = C • mordell (p : ℚ)) : p = q := by
  by_contra hne
  have := Fact.mk hp
  have := Fact.mk hq
  have hΔ := congrArg WeierstrassCurve.Δ h
  rw [WeierstrassCurve.variableChange_Δ, mordell_Δ, mordell_Δ] at hΔ
  have hw : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have key : (q : ℚ) ^ 2 = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * (p : ℚ) ^ 2 := by
    linear_combination (-1 / 432 : ℚ) * hΔ
  generalize ((C.u⁻¹ : ℚˣ) : ℚ) = w at key hw
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have v := congrArg (padicValRat p) key
  simp [padicValRat.pow, padicValRat.mul, hp0, hq0, hw, padicValRat.of_nat,
    padicValNat_primes hne, padicValNat_self] at v <;> omega

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  have hsub : {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (mordell (p : ℚ))} ⊆
      ⋃ E ∈ (S : Set (WeierstrassCurve ℚ)),
        {p : ℕ | p.Prime ∧ ∃ C : WeierstrassCurve.VariableChange ℚ,
          mordell (p : ℚ) = C • E} := by
    rintro p ⟨hp, hr⟩
    have hk : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    obtain ⟨E, hE, C, hC⟩ := hS _ (mordell_isElliptic hk) hr
    exact Set.mem_biUnion (Finset.mem_coe.2 hE) ⟨hp, C, hC⟩
  refine Set.Finite.subset (Set.Finite.biUnion S.finite_toSet fun E _ => ?_) hsub
  apply Set.Subsingleton.finite
  rintro p ⟨hp, C, hC⟩ q ⟨hq, D, hD⟩
  apply mordell_prime_eq hp hq (D * C⁻¹)
  rw [hD, hC, smul_smul, mul_assoc, inv_mul_cancel, mul_one]
