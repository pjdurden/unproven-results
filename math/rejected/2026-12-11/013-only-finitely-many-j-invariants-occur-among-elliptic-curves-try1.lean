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
/-- The j-invariant `c₄ ^ 3 / Δ` of a Weierstrass curve over `ℚ`. -/
def jInv (W : WeierstrassCurve ℚ) : ℚ :=
  W.c₄ ^ 3 / W.Δ

/-- Only finitely many j-invariants occur among elliptic curves over `ℚ` of rank above 21. -/
def Result : Prop :=
  Set.Finite {j : ℚ | ∃ W : WeierstrassCurve ℚ,
    W.IsElliptic ∧ (21 : Cardinal) < mwRank W ∧ jInv W = j}

-- @@ Proof
lemma jInv_smul (C : WeierstrassCurve.VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    jInv (C • E) = jInv E := by
  unfold jInv
  rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  first
    | (rw [mul_pow, ← pow_mul]; exact mul_div_mul_left _ _ (pow_ne_zero 12 hu))
    | (rw [mul_pow, ← pow_mul]; exact mul_div_mul_left _ _ (pow_ne_zero _ hu))
    | (by_cases hΔ : E.Δ = 0 <;> simp [hΔ, mul_pow, ← pow_mul, mul_div_mul_left, hu])

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  apply (S.image jInv).finite_toSet.subset
  rintro j ⟨W, hW, hr, rfl⟩
  obtain ⟨E, hE, C, rfl⟩ := hS W hW hr
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨E, hE, (jInv_smul C E).symm⟩)
