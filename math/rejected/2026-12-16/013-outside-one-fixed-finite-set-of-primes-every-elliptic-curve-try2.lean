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
/-- The prime support of a rational number: the primes dividing its numerator or its
denominator. -/
def primeSupport (q : ℚ) : Finset ℕ :=
  q.num.natAbs.primeFactors ∪ q.den.primeFactors

/-- There is a finite set `T` of primes, outside of which the discriminant of every
elliptic curve over `ℚ` of Mordell-Weil rank greater than `21` has `p`-adic valuation
divisible by `12`, and in particular never has `p`-adic valuation equal to `1`.
Infinitely many primes lie outside `T`. -/
def Result : Prop :=
  ∃ T : Finset ℕ,
    ({p : ℕ | p.Prime} \ (T : Set ℕ)).Infinite ∧
    ∀ W : WeierstrassCurve ℚ, W.IsElliptic → (21 : Cardinal) < mwRank W →
      ∀ p : ℕ, p.Prime → p ∉ T →
        (12 : ℤ) ∣ padicValRat p W.Δ ∧ padicValRat p W.Δ ≠ 1

-- @@ Proof
/-- A prime outside the prime support of a nonzero rational has valuation zero on it. -/
lemma padicValRat_eq_zero_of_notMem_primeSupport {q : ℚ} (hq : q ≠ 0) (p : ℕ)
    (hp : p.Prime) (h : p ∉ primeSupport q) : padicValRat p q = 0 := by
  have hnum : q.num ≠ 0 := by simpa using hq
  have hden : q.den ≠ 0 := (q.den_pos).ne'
  have h1 : ¬ p ∣ q.num.natAbs := fun hd =>
    h (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hd, by simpa using hnum⟩))
  have h2 : ¬ p ∣ q.den := fun hd =>
    h (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hden⟩))
  unfold padicValRat padicValInt
  rw [padicValNat.eq_zero_of_not_dvd h1, padicValNat.eq_zero_of_not_dvd h2]
  simp

/-- Valuation of a power of a nonzero rational, by induction from multiplicativity. -/
lemma padicValRat_pow_self (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (n : ℕ) :
    padicValRat p (q ^ n) = n * padicValRat p q := by
  induction n with
  | zero => simp [padicValRat, padicValInt]
  | succ n ih =>
    rw [pow_succ, padicValRat.mul (p := p) (pow_ne_zero n hq) hq, ih]
    push_cast
    ring

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  refine ⟨S.biUnion (fun E => primeSupport E.Δ), ?_, ?_⟩
  · exact Nat.infinite_setOf_prime.diff (Finset.finite_toSet _)
  · intro W hell hrank p hp hpT
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨E, hES, C, hWC⟩ := hS W hell hrank
    have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
    have hΔ : W.Δ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * E.Δ := by
      rw [hWC]
      exact_mod_cast WeierstrassCurve.variableChange_Δ (W := E) (C := C)
    have hdvd : (12 : ℤ) ∣ padicValRat p W.Δ := by
      by_cases hE : E.Δ = 0
      · have hw : W.Δ = 0 := by rw [hΔ, hE, mul_zero]
        rw [hw]
        simp [padicValRat, padicValInt]
      · have h0 : padicValRat p E.Δ = 0 := by
          refine padicValRat_eq_zero_of_notMem_primeSupport hE p hp ?_
          intro hmem
          exact hpT (Finset.mem_biUnion.mpr ⟨E, hES, hmem⟩)
        rw [hΔ, padicValRat.mul (p := p) (pow_ne_zero 12 hu) hE,
          padicValRat_pow_self p hu 12, h0, add_zero]
        exact ⟨padicValRat p ((C.u⁻¹ : ℚˣ) : ℚ), by push_cast; ring⟩
    refine ⟨hdvd, ?_⟩
    intro h1
    rw [h1] at hdvd
    have hle := Int.le_of_dvd one_pos hdvd
    norm_num at hle
