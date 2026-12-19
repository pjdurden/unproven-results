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

/-- Only finitely many rational numbers are j-invariants of elliptic curves over `ℚ`
of rank greater than 21. -/
def Result : Prop :=
  {j : ℚ | ∃ W : WeierstrassCurve ℚ, W.IsElliptic ∧ (21 : Cardinal) < mwRank W ∧
      jInv W = j}.Finite

-- @@ Proof
lemma jInv_aux (v c d : ℚ) (hv : v ≠ 0) : (v ^ 4 * c) ^ 3 / (v ^ 12 * d) = c ^ 3 / d := by
  rw [show (v ^ 4 * c) ^ 3 = v ^ 12 * c ^ 3 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hv)

lemma jInv_smul (C : WeierstrassCurve.VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    jInv (C • E) = jInv E := by
  unfold jInv
  simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    Units.val_pow_eq_pow_val]
  exact jInv_aux _ _ _ (by simp)

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  apply (S.image jInv).finite_toSet.subset
  rintro j ⟨W, hW, hr, rfl⟩
  obtain ⟨E, hE, C, rfl⟩ := hS W hW hr
  rw [jInv_smul]
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hE)
