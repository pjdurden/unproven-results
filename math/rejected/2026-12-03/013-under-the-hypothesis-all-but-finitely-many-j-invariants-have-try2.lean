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
/-- The `j`-invariant `c₄³ / Δ` of a Weierstrass curve over `ℚ`
(for an elliptic curve this is the usual `j`-invariant). -/
def jInv (W : WeierstrassCurve ℚ) : ℚ := W.c₄ ^ 3 / W.Δ

/-- Only finitely many rational numbers occur as the `j`-invariant of an elliptic curve
over `ℚ` of Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  Set.Finite {j : ℚ | ∃ W : WeierstrassCurve ℚ,
    W.IsElliptic ∧ jInv W = j ∧ (21 : Cardinal) < mwRank W}

-- @@ Proof
lemma jInv_smul (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    jInv (C • W) = jInv W := by
  unfold jInv
  rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
  try simp only [Units.val_inv_eq_inv_val]
  have hu : ((C.u : ℚ))⁻¹ ≠ 0 := inv_ne_zero (Units.ne_zero _)
  generalize ((C.u : ℚ))⁻¹ = v at hu ⊢
  rw [show (v ^ 4 * W.c₄) ^ 3 = v ^ 12 * W.c₄ ^ 3 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 hu)

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  apply (S.finite_toSet.image jInv).subset
  rintro j ⟨W, hW, rfl, hr⟩
  obtain ⟨E, hE, C, rfl⟩ := hS W hW hr
  exact ⟨E, Finset.mem_coe.mpr hE, (jInv_smul C E).symm⟩
