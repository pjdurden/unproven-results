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
/-- The short Weierstrass curve `y² = x³ + a x + b`. -/
def shortW (a b : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- The fiber at `t` of the family `y² = x³ + A(t) x + B(t)`. -/
def fiber (A B : Polynomial ℚ) (t : ℚ) : WeierstrassCurve ℚ :=
  shortW (A.eval t) (B.eval t)

/-- In a family `y² = x³ + A(t) x + B(t)` whose `j`-invariant is non-constant
(`A³` and `B²` linearly independent over `ℚ`), only finitely many rational fibers are
elliptic curves of rank greater than 21. -/
def Result : Prop :=
  ∀ A B : Polynomial ℚ,
    (∀ α β : ℚ, Polynomial.C α * A ^ 3 = Polynomial.C β * B ^ 2 → α = 0 ∧ β = 0) →
    Set.Finite {t : ℚ | (fiber A B t).IsElliptic ∧ (21 : Cardinal) < mwRank (fiber A B t)}

-- @@ Proof
lemma shortW_c₄ (a b : ℚ) : (shortW a b).c₄ = -48 * a := by
  first
  | (simp only [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring)
  | (simp [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring)
  | simp [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  | (norm_num [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring)

lemma shortW_c₆ (a b : ℚ) : (shortW a b).c₆ = -864 * b := by
  first
  | (simp only [shortW, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]; ring)
  | (simp [shortW, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]; ring)
  | simp [shortW, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
  | (norm_num [shortW, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]; ring)

lemma c_inv (E : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ) :
    (C • E).c₄ ^ 3 * E.c₆ ^ 2 = (C • E).c₆ ^ 2 * E.c₄ ^ 3 := by
  first
  | (rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆]; ring)
  | (simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆]; ring)
  | (simp [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆]; ring)

lemma c_zero (E : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    (h4 : E.c₄ = 0) (h6 : E.c₆ = 0) : (C • E).c₄ = 0 ∧ (C • E).c₆ = 0 := by
  constructor
  · first
    | rw [WeierstrassCurve.variableChange_c₄, h4, mul_zero]
    | simp [WeierstrassCurve.variableChange_c₄, h4]
  · first
    | rw [WeierstrassCurve.variableChange_c₆, h6, mul_zero]
    | simp [WeierstrassCurve.variableChange_c₆, h6]

lemma not_both_zero (W : WeierstrassCurve ℚ) (hW : W.IsElliptic)
    (h4 : W.c₄ = 0) (h6 : W.c₆ = 0) : False := by
  haveI := hW
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := by
    first
    | exact W.c_relation
    | (simp only [WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]; ring)
  rw [h4, h6] at hrel
  have h0 : (1728 : ℚ) * W.Δ = 0 := by rw [hrel]; ring
  have hΔ : W.Δ = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hu : IsUnit W.Δ := by
    first
    | exact hW.isUnit
    | exact W.isUnit_Δ
    | exact hW.1
  exact hu.ne_zero hΔ

/-- The polynomial whose roots are the parameters `t` at which the fiber can be
isomorphic to `E`. -/
def jpoly (A B : Polynomial ℚ) (E : WeierstrassCurve ℚ) : Polynomial ℚ :=
  Polynomial.C ((-48) ^ 3 * E.c₆ ^ 2) * A ^ 3 - Polynomial.C (864 ^ 2 * E.c₄ ^ 3) * B ^ 2

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩ A B hind
  classical
  have hfin : ∀ E ∈ S, Set.Finite {t : ℚ | jpoly A B E ≠ 0 ∧ (jpoly A B E).eval t = 0} := by
    intro E _
    by_cases hp : jpoly A B E = 0
    · simp [hp]
    · apply (jpoly A B E).roots.toFinset.finite_toSet.subset
      intro t ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hp).mpr ht.2
  apply (Set.Finite.biUnion S.finite_toSet (fun E hE => hfin E hE)).subset
  rintro t ⟨hell, hrank⟩
  obtain ⟨E, hE, C, hW⟩ := hS _ hell hrank
  refine Set.mem_iUnion₂.mpr ⟨E, hE, ?_⟩
  have h4 : (fiber A B t).c₄ = -48 * A.eval t := shortW_c₄ _ _
  have h6 : (fiber A B t).c₆ = -864 * B.eval t := shortW_c₆ _ _
  have hrel := c_inv E C
  rw [← hW, h4, h6] at hrel
  have heval : (jpoly A B E).eval t = 0 := by
    simp only [jpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow]
    linear_combination hrel
  refine ⟨?_, heval⟩
  intro hp
  have hp' : Polynomial.C ((-48) ^ 3 * E.c₆ ^ 2) * A ^ 3
      = Polynomial.C (864 ^ 2 * E.c₄ ^ 3) * B ^ 2 :=
    sub_eq_zero.mp (show Polynomial.C ((-48) ^ 3 * E.c₆ ^ 2) * A ^ 3
      - Polynomial.C (864 ^ 2 * E.c₄ ^ 3) * B ^ 2 = 0 from hp)
  obtain ⟨h1, h2⟩ := hind _ _ hp'
  have hc6 : E.c₆ = 0 := by simpa using h1
  have hc4 : E.c₄ = 0 := by simpa using h2
  obtain ⟨hz4, hz6⟩ := c_zero E C hc4 hc6
  rw [← hW] at hz4 hz6
  exact not_both_zero _ hell hz4 hz6
