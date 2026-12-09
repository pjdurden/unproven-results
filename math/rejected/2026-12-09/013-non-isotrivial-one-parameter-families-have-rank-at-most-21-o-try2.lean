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
/-- The short Weierstrass curve `y^2 = x^3 + a x + b` over `ℚ`. -/
def shortCurve (a b : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- The fibre at `t` of the family `y^2 = x^3 + a(t) x + b(t)`. -/
def fibre (a b : Polynomial ℚ) (t : ℚ) : WeierstrassCurve ℚ :=
  shortCurve (a.eval t) (b.eval t)

/-- For every non-isotrivial family `y^2 = x^3 + a(t) x + b(t)` (equivalently, `a^3` and `b^2`
linearly independent over `ℚ`), only finitely many rational `t` give a smooth fibre of
rank greater than 21. -/
def Result : Prop :=
  ∀ a b : Polynomial ℚ,
    (∀ c d : ℚ, Polynomial.C c * a ^ 3 + Polynomial.C d * b ^ 2 = 0 → c = 0 ∧ d = 0) →
    {t : ℚ | 4 * a.eval t ^ 3 + 27 * b.eval t ^ 2 ≠ 0 ∧
        (21 : Cardinal) < mwRank (fibre a b t)}.Finite

-- @@ Proof
/-- `c₄^3 / Δ`, the `j`-invariant with the convention `x / 0 = 0`. -/
def jInv (W : WeierstrassCurve ℚ) : ℚ := W.c₄ ^ 3 / W.Δ

lemma jInv_smul (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    jInv (C • W) = jInv W := by
  have h4 : (C • W).c₄ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * W.c₄ := by simp
  have hΔ : (C • W).Δ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * W.Δ := by simp
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  unfold jInv
  rw [h4, hΔ]
  by_cases h0 : W.Δ = 0
  · rw [h0]; simp
  · rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hu) h0) h0]
    ring

lemma c4_short (a b : ℚ) : (shortCurve a b).c₄ = -48 * a := by
  simp only [shortCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

lemma Δ_short (a b : ℚ) : (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

lemma jInv_short (a b : ℚ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    jInv (shortCurve a b) * (4 * a ^ 3 + 27 * b ^ 2) = 6912 * a ^ 3 := by
  have h16 : (-16 : ℚ) * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold jInv
  rw [c4_short, Δ_short, div_mul_eq_mul_div, div_eq_iff h16]
  ring

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩ a b hind
  have hJ : (jInv '' (S : Set (WeierstrassCurve ℚ))).Finite := S.finite_toSet.image _
  have key : {t : ℚ | 4 * a.eval t ^ 3 + 27 * b.eval t ^ 2 ≠ 0 ∧
        (21 : Cardinal) < mwRank (fibre a b t)} ⊆
      ⋃ j0 ∈ jInv '' (S : Set (WeierstrassCurve ℚ)),
        {t : ℚ | (Polynomial.C (6912 - 4 * j0) * a ^ 3
          + Polynomial.C (-(27 * j0)) * b ^ 2).IsRoot t} := by
    intro t ht
    obtain ⟨hD, hr⟩ := ht
    have hell : (fibre a b t).IsElliptic := by
      refine ⟨?_⟩
      show IsUnit (shortCurve (a.eval t) (b.eval t)).Δ
      rw [Δ_short]
      exact (mul_ne_zero (by norm_num) hD).isUnit
    obtain ⟨E, hE, C, hC⟩ := hS _ hell hr
    have hj : jInv (fibre a b t) = jInv E := by rw [hC, jInv_smul]
    have h2 : jInv (fibre a b t) * (4 * a.eval t ^ 3 + 27 * b.eval t ^ 2)
        = 6912 * a.eval t ^ 3 := jInv_short _ _ hD
    rw [hj] at h2
    rw [Set.mem_iUnion₂]
    refine ⟨jInv E, Set.mem_image_of_mem _ (Finset.mem_coe.mpr hE), ?_⟩
    show Polynomial.eval t (Polynomial.C (6912 - 4 * jInv E) * a ^ 3
      + Polynomial.C (-(27 * jInv E)) * b ^ 2) = 0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow]
    linear_combination (-1 : ℚ) * h2
  refine Set.Finite.subset ?_ key
  refine Set.Finite.biUnion hJ ?_
  intro j0 _
  apply Polynomial.finite_setOf_isRoot
  intro hp
  have h := hind _ _ hp
  linarith [h.1, h.2]
