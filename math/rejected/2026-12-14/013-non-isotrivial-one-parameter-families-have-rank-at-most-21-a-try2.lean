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
/-- In every non-isotrivial one-parameter polynomial family `W_t` of Weierstrass curves over `ℚ`
(that is, `c₄(t)³` is not a constant multiple of `Δ(t)`, equivalently the j-invariant is
non-constant), only finitely many rational parameters `t` give an elliptic curve of
Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  ∀ W : WeierstrassCurve (Polynomial ℚ),
    (∀ j₀ : ℚ, W.c₄ ^ 3 ≠ Polynomial.C j₀ * W.Δ) →
      {t : ℚ | (W.map (Polynomial.evalRingHom t)).IsElliptic ∧
        (21 : Cardinal) < mwRank (W.map (Polynomial.evalRingHom t))}.Finite

-- @@ Proof
theorem specialization_root (W : WeierstrassCurve (Polynomial ℚ)) (E : WeierstrassCurve ℚ)
    (φ : WeierstrassCurve.VariableChange ℚ) (t : ℚ)
    (hW : W.map (Polynomial.evalRingHom t) = φ • E) :
    E.Δ * (W.c₄.eval t) ^ 3 - E.c₄ ^ 3 * W.Δ.eval t = 0 := by
  have hc : (W.map (Polynomial.evalRingHom t)).c₄ = W.c₄.eval t := by
    rw [WeierstrassCurve.map_c₄]
    first | rfl | simp [Polynomial.coe_evalRingHom]
  have hd : (W.map (Polynomial.evalRingHom t)).Δ = W.Δ.eval t := by
    rw [WeierstrassCurve.map_Δ]
    first | rfl | simp [Polynomial.coe_evalRingHom]
  rw [← hc, ← hd, hW, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
  try simp only [Units.val_pow_eq_pow_val]
  ring

theorem family_poly_ne_zero (W : WeierstrassCurve (Polynomial ℚ)) (E : WeierstrassCurve ℚ)
    (hE : E.Δ ≠ 0) (hW' : ∀ j₀ : ℚ, W.c₄ ^ 3 ≠ Polynomial.C j₀ * W.Δ) :
    Polynomial.C E.Δ * W.c₄ ^ 3 - Polynomial.C (E.c₄ ^ 3) * W.Δ ≠ 0 := by
  intro hQ
  apply hW' (E.c₄ ^ 3 / E.Δ)
  have h1 : Polynomial.C E.Δ * W.c₄ ^ 3 = Polynomial.C (E.c₄ ^ 3) * W.Δ :=
    sub_eq_zero.mp hQ
  calc W.c₄ ^ 3 = Polynomial.C (E.Δ⁻¹) * (Polynomial.C E.Δ * W.c₄ ^ 3) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hE, Polynomial.C_1, one_mul]
    _ = Polynomial.C (E.c₄ ^ 3 / E.Δ) * W.Δ := by
        rw [h1, ← mul_assoc, ← Polynomial.C_mul, div_eq_inv_mul]

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩ W hW'
  classical
  have hfin : ∀ E ∈ (S : Set (WeierstrassCurve ℚ)),
      {t : ℚ | E.Δ ≠ 0 ∧
        (Polynomial.C E.Δ * W.c₄ ^ 3 - Polynomial.C (E.c₄ ^ 3) * W.Δ).eval t = 0}.Finite := by
    intro E _
    by_cases hE : E.Δ = 0
    · exact Set.finite_empty.subset (fun t ht => (ht.1 hE).elim)
    · have hQ := family_poly_ne_zero W E hE hW'
      exact (Polynomial.C E.Δ * W.c₄ ^ 3 - Polynomial.C (E.c₄ ^ 3) * W.Δ).roots.toFinset.finite_toSet.subset
        (fun t ht => by
          rw [Finset.mem_coe, Multiset.mem_toFinset]
          exact (Polynomial.mem_roots hQ).mpr ht.2)
  refine (Set.Finite.biUnion S.finite_toSet hfin).subset ?_
  intro t ht
  obtain ⟨hell, hrank⟩ := ht
  obtain ⟨E, hES, φ, hW⟩ := hS _ hell hrank
  have hu : IsUnit (W.map (Polynomial.evalRingHom t)).Δ := by
    haveI := hell
    first
      | exact WeierstrassCurve.isUnit_Δ
      | exact WeierstrassCurve.isUnit_Δ _
      | exact hell.isUnit
  have hEΔ : E.Δ ≠ 0 := by
    intro h0
    apply hu.ne_zero
    rw [hW, WeierstrassCurve.variableChange_Δ, h0, mul_zero]
  have key := specialization_root W E φ t hW
  have hev : (Polynomial.C E.Δ * W.c₄ ^ 3 - Polynomial.C (E.c₄ ^ 3) * W.Δ).eval t = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    first | exact key | linarith [key]
  exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_coe.mpr hES, ⟨hEΔ, hev⟩⟩
