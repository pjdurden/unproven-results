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
def shortW (a b : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- The fibre at `t` of the one-parameter family `y² = x³ + A(t) x + B(t)`. -/
def fam (A B : Polynomial ℚ) (t : ℚ) : WeierstrassCurve ℚ :=
  shortW (A.eval t) (B.eval t)

/-- A single constant `N` such that every polynomial family `y² = x³ + A(t) x + B(t)` with
`A³, B²` linearly independent over `ℚ` (non-constant `j`-invariant) has at most
`N * (3 deg A + 2 deg B)` rational parameters `t` whose elliptic fibre has rank above 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ A B : Polynomial ℚ,
    (∀ s r : ℚ, s • A ^ 3 + r • B ^ 2 = 0 → s = 0 ∧ r = 0) →
    ∃ T : Finset ℚ, T.card ≤ N * (3 * A.natDegree + 2 * B.natDegree) ∧
      ∀ t : ℚ, (fam A B t).IsElliptic → (21 : Cardinal) < mwRank (fam A B t) → t ∈ T

-- @@ Proof
/-- The variable-change invariant `c₄³ / Δ`. -/
def kappa (E : WeierstrassCurve ℚ) : ℚ := E.c₄ ^ 3 / E.Δ

lemma kappa_smul (C : WeierstrassCurve.VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    kappa (C • E) = kappa E := by
  unfold kappa
  rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
  by_cases hΔ : E.Δ = 0
  · simp [hΔ]
  · first
      | (rw [div_eq_div_iff (mul_ne_zero (by simp) hΔ) hΔ]; ring)
      | (rw [div_eq_div_iff (mul_ne_zero (by simp) hΔ) hΔ]; (try push_cast); ring)
      | (field_simp; ring)
      | field_simp

lemma fam_c₄ (A B : Polynomial ℚ) (t : ℚ) : (fam A B t).c₄ = -48 * A.eval t := by
  simp only [fam, shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;>
    ring

lemma fam_Δ (A B : Polynomial ℚ) (t : ℚ) :
    (fam A B t).Δ = -16 * (4 * A.eval t ^ 3 + 27 * B.eval t ^ 2) := by
  simp only [fam, shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
    ring

/-- Fibres with `c₄³/Δ = k` are roots of this polynomial. -/
def jPoly (A B : Polynomial ℚ) (k : ℚ) : Polynomial ℚ :=
  (64 * k - 110592) • A ^ 3 + (432 * k) • B ^ 2

lemma jPoly_ne_zero (A B : Polynomial ℚ)
    (hAB : ∀ s r : ℚ, s • A ^ 3 + r • B ^ 2 = 0 → s = 0 ∧ r = 0) (k : ℚ) :
    jPoly A B k ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := hAB _ _ h
  have hk : k = 0 := by linarith
  rw [hk] at h1
  norm_num at h1

lemma jPoly_natDegree (A B : Polynomial ℚ) (k : ℚ) :
    (jPoly A B k).natDegree ≤ 3 * A.natDegree + 2 * B.natDegree := by
  unfold jPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega))
  · exact (Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega))

lemma roots_card_le (p : Polynomial ℚ) : p.roots.toFinset.card ≤ p.natDegree := by
  first
    | exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    | exact (Multiset.toFinset_card_le).trans (Polynomial.card_roots' _)
    | exact Polynomial.card_roots_toFinset_le_natDegree p

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  refine ⟨S.card, fun A B hAB => ?_⟩
  refine ⟨S.biUnion (fun E => (jPoly A B (kappa E)).roots.toFinset), ?_, ?_⟩
  · calc (S.biUnion (fun E => (jPoly A B (kappa E)).roots.toFinset)).card
        ≤ ∑ E ∈ S, ((jPoly A B (kappa E)).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ S.card • (3 * A.natDegree + 2 * B.natDegree) :=
          Finset.sum_le_card_nsmul _ _ _ (fun E _ =>
            (roots_card_le _).trans (jPoly_natDegree A B _))
      _ = S.card * (3 * A.natDegree + 2 * B.natDegree) := smul_eq_mul _ _
  · intro t ht hr
    obtain ⟨E, hE, C, hC⟩ := hS (fam A B t) ht hr
    have hΔ : (fam A B t).Δ ≠ 0 := by
      haveI := ht
      first
        | exact ht.isUnit.ne_zero
        | exact WeierstrassCurve.isUnit_Δ.ne_zero
        | exact (fam A B t).isUnit_Δ.ne_zero
    have hk : kappa (fam A B t) = kappa E := by rw [hC, kappa_smul]
    have heq : (fam A B t).c₄ ^ 3 = kappa E * (fam A B t).Δ := by
      rw [← hk]
      unfold kappa
      first
        | exact (div_mul_cancel₀ _ hΔ).symm
        | field_simp
    rw [fam_c₄, fam_Δ] at heq
    have hroot : (jPoly A B (kappa E)).eval t = 0 := by
      simp only [jPoly, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
        smul_eq_mul]
      linear_combination heq
    exact Finset.mem_biUnion.2 ⟨E, hE, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (jPoly_ne_zero A B hAB _)).2 hroot)⟩
