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
/-- Every elliptic curve over `ℚ` of rank greater than 21 has `j`-invariant whose denominator
has no prime factor beyond a fixed bound `N`; equivalently such curves have potentially good
reduction at every prime `p > N`. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], (21 : Cardinal) < mwRank W →
    ∀ p : ℕ, p.Prime → N < p → ¬ (p ∣ W.j.den)

-- @@ Proof
open Classical in
/-- Denominator of the `j`-invariant of an elliptic curve, and `1` for singular curves. -/
def jDen (E : WeierstrassCurve ℚ) : ℕ :=
  if h : E.IsElliptic then (@WeierstrassCurve.j ℚ _ E h).den else 1

lemma jDen_pos (E : WeierstrassCurve ℚ) : 0 < jDen E := by
  unfold jDen
  split
  · first
      | exact Rat.den_pos _
      | exact Rat.pos _
      | exact Nat.pos_of_ne_zero (Rat.den_nz _)
      | positivity
  · exact Nat.one_pos

lemma jDen_eq (E : WeierstrassCurve ℚ) [h : E.IsElliptic] : jDen E = E.j.den := by
  unfold jDen
  first
    | rw [dif_pos h]
    | simp [h]

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  refine ⟨∏ E ∈ S, jDen E, ?_⟩
  intro W hW hrank p _hp hlt hdvd
  obtain ⟨E, hES, C, hWE⟩ := hS W hW hrank
  have hE : E.IsElliptic := by
    have h1 : E = C⁻¹ • W := by rw [hWE, inv_smul_smul]
    rw [h1]
    infer_instance
  have hj : W.j = E.j := by
    subst hWE
    first
      | exact WeierstrassCurve.variableChange_j C E
      | exact WeierstrassCurve.variableChange_j E C
      | exact WeierstrassCurve.variableChange_j
      | simp
  have hdiv : W.j.den ∣ ∏ E ∈ S, jDen E := by
    rw [hj, ← jDen_eq E]
    exact Finset.dvd_prod_of_mem _ hES
  have hpos : 0 < ∏ E ∈ S, jDen E := Finset.prod_pos (fun E _ => jDen_pos E)
  have hle := Nat.le_of_dvd hpos (dvd_trans hdvd hdiv)
  omega
