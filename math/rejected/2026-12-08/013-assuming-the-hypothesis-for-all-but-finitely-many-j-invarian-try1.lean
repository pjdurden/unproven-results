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
/-- For all but finitely many rationals `j`, every elliptic curve over `ℚ` with
j-invariant `j` (including all of its infinitely many twists) has rank at most 21. -/
def Result : Prop :=
  ∀ᶠ j in Filter.cofinite, ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    W.j = j → mwRank W ≤ 21

-- @@ Proof
open Classical in
/-- The j-invariant of a curve if it is elliptic, and `0` otherwise. -/
def jOrZero (E : WeierstrassCurve ℚ) : ℚ :=
  if h : E.IsElliptic then (haveI := h; E.j) else 0

lemma jOrZero_of (E : WeierstrassCurve ℚ) [h : E.IsElliptic] : jOrZero E = E.j := by
  unfold jOrZero
  rw [dif_pos h]

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  have hfin : {j : ℚ | ¬ ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      W.j = j → mwRank W ≤ 21}.Finite := by
    apply (S.image jOrZero).finite_toSet.subset
    intro j hj
    rw [Set.mem_setOf_eq] at hj
    by_contra hnot
    apply hj
    intro W hW hjW
    by_contra hr
    obtain ⟨E, hES, C, rfl⟩ := hS W hW (not_le.mp hr)
    haveI := hW
    haveI hEell : E.IsElliptic := by
      rw [← inv_smul_smul C E]
      infer_instance
    apply hnot
    rw [Finset.coe_image]
    exact ⟨E, Finset.mem_coe.mpr hES, by
      rw [jOrZero_of, ← hjW, WeierstrassCurve.variableChange_j]⟩
  exact Filter.eventually_cofinite.mpr hfin
