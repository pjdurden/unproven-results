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
/-- `HasJInvariant W q` says that `W` is an elliptic curve over `ℚ` whose `j`-invariant
is the rational number `q`. -/
def HasJInvariant (W : WeierstrassCurve ℚ) (q : ℚ) : Prop :=
  ∃ _ : W.IsElliptic, W.j = q

/-- There is a finite set `J` of rational numbers such that every `q` outside `J` is the
`j`-invariant of some elliptic curve over `ℚ`, and every elliptic curve over `ℚ` with
`j`-invariant `q` has Mordell-Weil rank at most `21`; there are infinitely many such `q`,
and elliptic curves with distinct `j`-invariants are never `ℚ`-isomorphic. -/
def Result : Prop :=
  ∃ J : Finset ℚ,
    (∀ q : ℚ, q ∉ J → ∃ W : WeierstrassCurve ℚ, HasJInvariant W q) ∧
    (∀ q : ℚ, q ∉ J → ∀ W : WeierstrassCurve ℚ, HasJInvariant W q → mwRank W ≤ 21) ∧
    ((↑J : Set ℚ)ᶜ).Infinite ∧
    (∀ (q q' : ℚ) (W W' : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
      HasJInvariant W q → HasJInvariant W' q' → W = C • W' → q = q')

-- @@ Proof
lemma hasJInvariant_iff {W : WeierstrassCurve ℚ} {q : ℚ} :
    HasJInvariant W q ↔ ∃ _ : W.IsElliptic, W.j = q := Iff.rfl

/-- Equal curves have equal `j`-invariants. -/
lemma j_congr {W W' : WeierstrassCurve ℚ} (hW : W.IsElliptic) (hW' : W'.IsElliptic)
    (h : W = W') : W.j = W'.j := by
  subst h
  rfl

/-- The `j`-invariant of `W` if `W` is elliptic, and `0` otherwise. -/
noncomputable def jOrZero (W : WeierstrassCurve ℚ) : ℚ :=
  @dite ℚ W.IsElliptic (Classical.propDecidable _) (fun _ => W.j) (fun _ => 0)

lemma jOrZero_eq_j {W : WeierstrassCurve ℚ} (h : W.IsElliptic) : jOrZero W = W.j :=
  dif_pos h

/-- Ellipticity descends along an admissible change of variables. -/
lemma isElliptic_of_smul_eq {W E : WeierstrassCurve ℚ}
    {C : WeierstrassCurve.VariableChange ℚ} (hW : W.IsElliptic) (h : W = C • E) :
    E.IsElliptic := by
  haveI := hW
  have hE : E = C⁻¹ • W := by rw [h, inv_smul_smul]
  rw [hE]
  infer_instance

/-- `ℚ`-isomorphic elliptic curves have the same `j`-invariant. -/
lemma j_unique {W W' : WeierstrassCurve ℚ} {q q' : ℚ}
    (C : WeierstrassCurve.VariableChange ℚ)
    (h1 : HasJInvariant W q) (h2 : HasJInvariant W' q') (h : W = C • W') : q = q' := by
  obtain ⟨hW, hq⟩ := hasJInvariant_iff.mp h1
  obtain ⟨hW', hq'⟩ := hasJInvariant_iff.mp h2
  haveI := hW
  haveI := hW'
  have h3 : W.j = (C • W').j := j_congr hW inferInstance h
  rw [← hq, h3, WeierstrassCurve.variableChange_j, hq']

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  refine ⟨S.image jOrZero, ?_, ?_, ?_, ?_⟩
  · intro q _
    refine ⟨WeierstrassCurve.ofJ q, hasJInvariant_iff.mpr ⟨inferInstance, ?_⟩⟩
    rw [WeierstrassCurve.ofJ_j]
  · intro q hq W hW
    obtain ⟨hell, hj⟩ := hasJInvariant_iff.mp hW
    haveI := hell
    by_contra hrank
    obtain ⟨E, hES, C, hEq⟩ := hS W hell (not_le.mp hrank)
    haveI hE : E.IsElliptic := isElliptic_of_smul_eq hell hEq
    refine hq (Finset.mem_image.mpr ⟨E, hES, ?_⟩)
    have h3 : W.j = (C • E).j := j_congr hell inferInstance hEq
    have h4 : (C • E).j = E.j := by rw [WeierstrassCurve.variableChange_j]
    rw [jOrZero_eq_j hE, ← hj, h3, h4]
  · exact (S.image jOrZero).finite_toSet.infinite_compl
  · intro q q' W W' C h1 h2 h
    exact j_unique C h1 h2 h
