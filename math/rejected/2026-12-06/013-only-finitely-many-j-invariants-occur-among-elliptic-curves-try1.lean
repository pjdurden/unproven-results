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
/-- The j-invariant `c₄³ / Δ` of a Weierstrass curve over `ℚ`. -/
def jInv (W : WeierstrassCurve ℚ) : ℚ := W.c₄ ^ 3 / W.Δ

/-- Only finitely many rational numbers occur as j-invariants of elliptic curves over `ℚ`
of Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  Set.Finite {j : ℚ | ∃ W : WeierstrassCurve ℚ,
    W.IsElliptic ∧ (21 : Cardinal) < mwRank W ∧ jInv W = j}

-- @@ Proof
theorem key_alg (u c d : ℚ) (hu : u ≠ 0) :
    (u ^ 4 * c) ^ 3 / (u ^ 12 * d) = c ^ 3 / d := by
  have h : (u ^ 4 * c) ^ 3 = u ^ 12 * c ^ 3 := by ring
  rw [h, mul_div_mul_left _ _ (pow_ne_zero 12 hu)]

theorem jInv_smul (C : WeierstrassCurve.VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    jInv (C • E) = jInv E := by
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have hc : (C • E).c₄ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * E.c₄ := by
    first
    | exact WeierstrassCurve.variableChange_c₄ ..
    | rw [WeierstrassCurve.variableChange_c₄]
    | simp [WeierstrassCurve.variableChange_c₄]
    | simp
  have hd : (C • E).Δ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * E.Δ := by
    first
    | exact WeierstrassCurve.variableChange_Δ ..
    | rw [WeierstrassCurve.variableChange_Δ]
    | simp [WeierstrassCurve.variableChange_Δ]
    | simp
  show (C • E).c₄ ^ 3 / (C • E).Δ = E.c₄ ^ 3 / E.Δ
  rw [hc, hd]
  exact key_alg _ _ _ hu

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  apply Set.Finite.subset (S.finite_toSet.image jInv)
  rintro j ⟨W, hW, hr, rfl⟩
  obtain ⟨E, hE, C, rfl⟩ := hS W hW hr
  exact ⟨E, hE, (jInv_smul C E).symm⟩
