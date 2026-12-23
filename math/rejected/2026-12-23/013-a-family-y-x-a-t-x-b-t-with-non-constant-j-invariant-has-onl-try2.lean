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
/-- The specialization at `t` of the family `y² = x³ + A(t) x + B(t)`. -/
def fam (A B : Polynomial ℚ) (t : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A.eval t, a₆ := B.eval t }

/-- In a family with `A³`, `B²` linearly independent (non-constant `j`), only finitely many
rational parameters give an elliptic curve of rank greater than 21. -/
def Result : Prop :=
  ∀ A B : Polynomial ℚ,
    (∀ α β : ℚ, Polynomial.C α * A ^ 3 = Polynomial.C β * B ^ 2 → α = 0 ∧ β = 0) →
    {t : ℚ | (fam A B t).IsElliptic ∧ (21 : Cardinal) < mwRank (fam A B t)}.Finite

-- @@ Proof
lemma fam_c₄ (A B : Polynomial ℚ) (t : ℚ) : (fam A B t).c₄ = -48 * A.eval t := by
  simp only [fam, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma fam_c₆ (A B : Polynomial ℚ) (t : ℚ) : (fam A B t).c₆ = -864 * B.eval t := by
  simp only [fam, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

lemma rel_of_eq (A B : Polynomial ℚ) (t : ℚ) (E : WeierstrassCurve ℚ)
    (Cv : WeierstrassCurve.VariableChange ℚ) (h : fam A B t = Cv • E) :
    ∃ v : ℚ, -48 * A.eval t = v ^ 4 * E.c₄ ∧ -864 * B.eval t = v ^ 6 * E.c₆ := by
  have h4 := congrArg WeierstrassCurve.c₄ h
  have h6 := congrArg WeierstrassCurve.c₆ h
  rw [fam_c₄] at h4
  rw [fam_c₆] at h6
  first
    | rw [WeierstrassCurve.variableChange_c₄] at h4
    | simp only [WeierstrassCurve.variableChange_c₄] at h4
  first
    | rw [WeierstrassCurve.variableChange_c₆] at h6
    | simp only [WeierstrassCurve.variableChange_c₆] at h6
  refine ⟨((Cv.u⁻¹ : ℚˣ) : ℚ), ?_, ?_⟩
  · first
      | exact h4
      | (rw [h4]; push_cast; ring)
      | (rw [h4]; simp)
      | rw [h4]
  · first
      | exact h6
      | (rw [h6]; push_cast; ring)
      | (rw [h6]; simp)
      | rw [h6]

def relPoly (A B : Polynomial ℚ) (E : WeierstrassCurve ℚ) : Polynomial ℚ :=
  Polynomial.C ((-48) ^ 3 * E.c₆ ^ 2) * A ^ 3 - Polynomial.C (E.c₄ ^ 3 * 864 ^ 2) * B ^ 2

theorem main : Hypothesis → Result := by
  intro hyp A B hind
  obtain ⟨S, hS⟩ := hyp
  classical
  have hA : A ≠ 0 := by
    intro hA0
    have := hind 1 0 (by simp [hA0])
    exact one_ne_zero this.1
  have hsub : {t : ℚ | (fam A B t).IsElliptic ∧ (21 : Cardinal) < mwRank (fam A B t)} ⊆
      ↑(A.roots.toFinset ∪ S.biUnion (fun E => (relPoly A B E).roots.toFinset)) := by
    intro t ht
    have ht' : (fam A B t).IsElliptic ∧ (21 : Cardinal) < mwRank (fam A B t) := ht
    obtain ⟨hell, hrank⟩ := ht'
    obtain ⟨E, hE, Cv, hW⟩ := hS (fam A B t) hell hrank
    obtain ⟨v, h4, h6⟩ := rel_of_eq A B t E Cv hW
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
    by_cases hP : relPoly A B E = 0
    · left
      unfold relPoly at hP
      have hβ := (hind _ _ (sub_eq_zero.mp hP)).2
      have hc4 : E.c₄ = 0 := by
        first
          | simpa using hβ
          | (norm_num at hβ; exact hβ)
      have hAt : A.eval t = 0 := by
        rw [hc4, mul_zero] at h4
        linarith
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hA).mpr hAt)
    · right
      have heval : (relPoly A B E).eval t = 0 := by
        simp only [relPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow]
        have e1 : (-48 * A.eval t) ^ 3 = (v ^ 4 * E.c₄) ^ 3 := by rw [h4]
        have e2 : (-864 * B.eval t) ^ 2 = (v ^ 6 * E.c₆) ^ 2 := by rw [h6]
        linear_combination E.c₆ ^ 2 * e1 - E.c₄ ^ 3 * e2
      exact ⟨E, hE, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr heval)⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub
