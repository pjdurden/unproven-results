-- @@ Hyp
/-- The generating set `{z₁, …, zₙ, e^{z₁}, …, e^{zₙ}}`. -/
def schanuelGens {n : ℕ} (z : Fin n → ℂ) : Set ℂ :=
  Set.range z ∪ Set.range (fun i => Complex.exp (z i))

/-- Schanuel's conjecture: if `z₁, …, zₙ` are linearly independent over `ℚ`, then
`ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ})` has transcendence degree at least `n` over `ℚ`.
This is stated as: the field contains `n` elements that are algebraically independent
over `ℚ`. Algebraic independence inside the subfield is the same as in `ℂ`, because
the inclusion map is an injective `ℚ`-algebra map. -/
def Hypothesis : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    ∃ f : Fin n → ℂ,
      (∀ i, f i ∈ IntermediateField.adjoin ℚ (schanuelGens z)) ∧
      AlgebraicIndependent ℚ f

-- @@ Stmt
/-- `e^e` is irrational, and more strongly `e^e` is not a rational function of `e`
with rational coefficients: there is no relation `q(e) * e^e = p(e)` with `q ≠ 0`. -/
def Result : Prop :=
  (∀ r : ℚ, Complex.exp (Complex.exp 1) ≠ (r : ℂ)) ∧
  ∀ p q : Polynomial ℚ, q ≠ 0 →
    Polynomial.aeval (Complex.exp 1) q * Complex.exp (Complex.exp 1) ≠
      Polynomial.aeval (Complex.exp 1) p

-- @@ Proof
/-- Values of rational polynomials at a point of a subalgebra stay in the subalgebra. -/
lemma aeval_mem_subalgebra {A : Type*} [CommRing A] [Algebra ℚ A] (S : Subalgebra ℚ A)
    {x : A} (hx : x ∈ S) (r : Polynomial ℚ) : Polynomial.aeval x r ∈ S := by
  refine Polynomial.induction_on r (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · rw [Polynomial.aeval_C]; exact S.algebraMap_mem a
  · rw [map_add]; exact add_mem hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact mul_mem ih hx

lemma mem_algCl_of_isAlgebraic {x : ℂ} (hx : IsAlgebraic ℚ x) :
    x ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 hx

lemma isAlgebraic_of_mem_algCl {x : ℂ} (hx : x ∈ algebraicClosure ℚ ℂ) :
    IsAlgebraic ℚ x :=
  mem_algebraicClosure_iff.1 hx

/-- Step 1: Schanuel with `n = 1`, `z = 1` gives that `e` is transcendental. -/
lemma exp_one_transcendental (h : Hypothesis) : Transcendental ℚ (Complex.exp 1) := by
  intro halg
  have hlin : LinearIndependent ℚ (fun _ : Fin 1 => (1 : ℂ)) := by
    rw [linearIndependent_unique_iff]; exact one_ne_zero
  obtain ⟨f, hf, hind⟩ := h 1 (fun _ => (1 : ℂ)) hlin
  have hle : IntermediateField.adjoin ℚ (schanuelGens (fun _ : Fin 1 => (1 : ℂ))) ≤
      algebraicClosure ℚ ℂ := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hw
    rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact mem_algCl_of_isAlgebraic isAlgebraic_one
    · exact mem_algCl_of_isAlgebraic halg
  exact hind.transcendental 0 (isAlgebraic_of_mem_algCl (hle (hf 0)))

/-- Step 2: `1, e` are linearly independent over `ℚ`. -/
lemma linInd_one_exp (he : Transcendental ℚ (Complex.exp 1)) :
    LinearIndependent ℚ ![(1 : ℂ), Complex.exp 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hst' : (s : ℂ) + (t : ℂ) * Complex.exp 1 = 0 := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, eq_ratCast, eq_ratCast] at hst
    exact hst
  by_cases ht : t = 0
  · subst ht
    refine ⟨?_, rfl⟩
    simpa using hst'
  · exfalso
    apply he
    have ht' : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 ht
    have hx : Complex.exp 1 = ((-s / t : ℚ) : ℂ) := by
      push_cast
      rw [eq_div_iff ht']
      linear_combination hst'
    rw [hx, ← eq_ratCast (algebraMap ℚ ℂ)]
    exact isAlgebraic_algebraMap _

/-- The field `ℚ(x)` inside `ℂ`. -/
abbrev Qx (x : ℂ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({x} : Set ℂ)

lemma self_mem_Qx (x : ℂ) : x ∈ Qx x :=
  IntermediateField.mem_adjoin_simple_self ℚ x

/-- The generator `x` as an element of `ℚ(x)`. -/
def genQx (x : ℂ) : Qx x := ⟨x, self_mem_Qx x⟩

/-- Step 5: `ℚ(x)` is algebraic over the ring `ℚ[x]`. -/
lemma qx_isAlgebraic (x : ℂ) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ ({genQx x} : Set (Qx x))) (Qx x) := by
  constructor
  intro y
  have hgen : genQx x ∈ Algebra.adjoin ℚ ({genQx x} : Set (Qx x)) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hcoe : ∀ r : Polynomial ℚ,
      ((Polynomial.aeval (genQx x) r : Qx x) : ℂ) = Polynomial.aeval x r := by
    intro r
    exact (Polynomial.aeval_algHom_apply (Qx x).val (genQx x) r).symm
  obtain ⟨p, q, hy⟩ : ∃ p q : Polynomial ℚ,
      (y : ℂ) = Polynomial.aeval x p / Polynomial.aeval x q :=
    (IntermediateField.mem_adjoin_simple_iff ℚ (y : ℂ)).1 y.2
  by_cases hq0 : Polynomial.aeval x q = 0
  · have hy0 : y = 0 := by
      apply Subtype.ext
      simp [hy, hq0]
    rw [hy0]
    exact isAlgebraic_zero
  · have hmul : Polynomial.aeval (genQx x) q * y = Polynomial.aeval (genQx x) p := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul]
      rw [hcoe, hcoe, hy]
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hq0, mul_one]
    have hbq : (⟨Polynomial.aeval (genQx x) q, aeval_mem_subalgebra _ hgen q⟩ :
        Algebra.adjoin ℚ ({genQx x} : Set (Qx x))) ≠ 0 := by
      intro h0
      have h1 : Polynomial.aeval (genQx x) q = 0 := congrArg Subtype.val h0
      have h2 : ((Polynomial.aeval (genQx x) q : Qx x) : ℂ) = ((0 : Qx x) : ℂ) := by
        rw [h1]
      rw [hcoe] at h2
      exact hq0 (by simpa using h2)
    refine ⟨Polynomial.C ⟨Polynomial.aeval (genQx x) q, aeval_mem_subalgebra _ hgen q⟩ *
        Polynomial.X -
        Polynomial.C ⟨Polynomial.aeval (genQx x) p, aeval_mem_subalgebra _ hgen p⟩, ?_, ?_⟩
    · intro hP
      apply hbq
      have e1 := congrArg (Polynomial.eval 1) hP
      have e0 := congrArg (Polynomial.eval 0) hP
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero, mul_one, mul_zero, zero_sub,
        neg_eq_zero] at e1 e0
      rw [e0, sub_zero] at e1
      exact e1
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
        sub_eq_zero]
      exact hmul

/-- Step 5 (conclusion): `ℚ(x)` cannot contain two algebraically independent numbers. -/
lemma no_two_indep (x : ℂ) (f : Fin 2 → ℂ) (hf : ∀ i, f i ∈ Qx x)
    (hind : AlgebraicIndependent ℚ f) : False := by
  have hg : AlgebraicIndependent ℚ (fun i => (⟨f i, hf i⟩ : Qx x)) := by
    apply AlgebraicIndependent.of_comp (Qx x).val
    exact hind
  have halg := qx_isAlgebraic x
  have h1 := hg.lift_cardinalMk_le_trdeg
  have h2 : Algebra.trdeg ℚ (Qx x) ≤ Cardinal.mk ({genQx x} : Set (Qx x)) := by
    first
    | exact Algebra.trdeg_le_cardinalMk
    | exact AlgebraicIndependent.trdeg_le_cardinalMk
    | exact IsTranscendenceBasis.trdeg_le_cardinalMk
    | exact Algebra.IsAlgebraic.trdeg_le_cardinalMk
    | exact IntermediateField.trdeg_le_cardinalMk
    | exact Subalgebra.trdeg_le_cardinalMk
    | exact Transcendental.trdeg_le_cardinalMk
    | exact MvPolynomial.trdeg_le_cardinalMk
    | exact Cardinal.trdeg_le_cardinalMk
    | exact Algebra.trdeg_le_cardinalMk (alg := halg)
    | exact AlgebraicIndependent.trdeg_le_cardinalMk (alg := halg)
    | exact IsTranscendenceBasis.trdeg_le_cardinalMk (alg := halg)
    | apply Algebra.trdeg_le_cardinalMk
    | apply AlgebraicIndependent.trdeg_le_cardinalMk
    | apply IsTranscendenceBasis.trdeg_le_cardinalMk
    | apply Algebra.IsAlgebraic.trdeg_le_cardinalMk
    | apply IntermediateField.trdeg_le_cardinalMk
    | exact Algebra.trdeg_le_cardinalMk ℚ (Qx x) ({genQx x} : Set (Qx x))
    | exact Algebra.trdeg_le_cardinalMk (Qx x) ({genQx x} : Set (Qx x))
    | exact AlgebraicIndependent.trdeg_le_cardinalMk ({genQx x} : Set (Qx x))
  have h3 := h1.trans (Cardinal.lift_le.2 h2)
  have h4 : ((2 : ℕ) : Cardinal.{0}) ≤ ((1 : ℕ) : Cardinal.{0}) := by
    first
    | (simp at h3)
    | simpa using h3
  first
  | exact absurd (Cardinal.natCast_le.1 h4) (by norm_num)
  | exact absurd (Nat.cast_le.1 h4) (by norm_num)

theorem main : Hypothesis → Result := by
  intro h
  have he := exp_one_transcendental h
  have hpoly : ∀ p q : Polynomial ℚ, q ≠ 0 →
      Polynomial.aeval (Complex.exp 1) q * Complex.exp (Complex.exp 1) ≠
        Polynomial.aeval (Complex.exp 1) p := by
    intro p q hq hpq
    have hq0 : Polynomial.aeval (Complex.exp 1) q ≠ 0 := fun h0 => he ⟨q, hq, h0⟩
    have hE : Complex.exp 1 ∈ Qx (Complex.exp 1) := self_mem_Qx _
    have hmem : ∀ r : Polynomial ℚ,
        Polynomial.aeval (Complex.exp 1) r ∈ Qx (Complex.exp 1) :=
      fun r => aeval_mem_subalgebra (Qx (Complex.exp 1)).toSubalgebra hE r
    have hexpE : Complex.exp (Complex.exp 1) ∈ Qx (Complex.exp 1) := by
      have hdiv : Complex.exp (Complex.exp 1) =
          Polynomial.aeval (Complex.exp 1) p / Polynomial.aeval (Complex.exp 1) q := by
        rw [eq_div_iff hq0, ← hpq, mul_comm]
      rw [hdiv]
      exact div_mem (hmem p) (hmem q)
    obtain ⟨f, hf, hind⟩ := h 2 ![(1 : ℂ), Complex.exp 1] (linInd_one_exp he)
    have hK : IntermediateField.adjoin ℚ (schanuelGens ![(1 : ℂ), Complex.exp 1]) ≤
        Qx (Complex.exp 1) := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      simp only [schanuelGens, Set.mem_union, Set.mem_range] at hw
      rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
      all_goals
        first
        | exact one_mem (Qx (Complex.exp 1))
        | exact hE
        | exact hexpE
    exact no_two_indep (Complex.exp 1) f (fun i => hK (hf i)) hind
  refine ⟨fun r hr => ?_, hpoly⟩
  apply hpoly (Polynomial.C r) 1 one_ne_zero
  rw [map_one, one_mul, Polynomial.aeval_C, hr]
  exact (eq_ratCast (algebraMap ℚ ℂ) r).symm
