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
/-- Both `π` and `e` are transcendental over `ℚ`. -/
def Result : Prop := Transcendental ℚ Real.pi ∧ Transcendental ℚ (Real.exp 1)

-- @@ Proof
lemma transc_of_algIndep {ι : Type} {f : ι → ℂ} (hf : AlgebraicIndependent ℚ f) (i : ι) :
    Transcendental ℚ (f i) := by
  first
  | exact hf.transcendental i
  | intro h
    obtain ⟨p, hp0, hp⟩ := h
    have hq : MvPolynomial.aeval f
        (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) p) = 0 := by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact hp
    have h0 : Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) p = 0 := by
      first
      | exact (injective_iff_map_eq_zero (MvPolynomial.aeval f)).1 hf _ hq
      | (apply hf; rw [hq, map_zero])
    have h1 := congrArg (MvPolynomial.aeval (fun _ : ι => (Polynomial.X : Polynomial ℚ))) h0
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_X_left_apply,
      map_zero] at h1
    exact hp0 h1

lemma alg_of_mem_adjoin {S : Set ℂ} (hS : ∀ x ∈ S, IsAlgebraic ℚ x) {y : ℂ}
    (hy : y ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic ℚ y := by
  first
  | have hle : IntermediateField.adjoin ℚ S ≤ algebraicClosure ℚ ℂ := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hx' := hS x hx
      simpa [mem_algebraicClosure_iff] using hx'
    have h2 := hle hy
    simpa [mem_algebraicClosure_iff] using h2
  | have hle : IntermediateField.adjoin ℚ S ≤ algebraicClosure ℚ ℂ := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hx' := hS x hx
      simpa [IntermediateField.mem_algebraicClosure_iff] using hx'
    have h2 := hle hy
    simpa [IntermediateField.mem_algebraicClosure_iff] using h2
  | have hA : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ S) :=
      IntermediateField.isAlgebraic_adjoin (fun x hx => (hS x hx).isIntegral)
    have h3 := hA.isAlgebraic (⟨y, hy⟩ : IntermediateField.adjoin ℚ S)
    simpa [IntermediateField.isAlgebraic_iff] using h3

lemma linInd_single {c : ℂ} (hc : c ≠ 0) : LinearIndependent ℚ (fun _ : Fin 1 => c) := by
  first
  | exact linearIndependent_unique _ hc
  | exact (linearIndependent_unique_iff _).2 hc
  | rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [Fin.sum_univ_one] at hg
    exact (smul_eq_zero.1 hg).resolve_right hc

lemma ofReal_alg {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) := by
  obtain ⟨p, hp0, hp⟩ := hx
  refine ⟨p, hp0, ?_⟩
  have h1 : Polynomial.aeval (algebraMap ℝ ℂ x) p = algebraMap ℝ ℂ (Polynomial.aeval x p) := by
    first
    | rw [Polynomial.aeval_algebraMap_apply]
    | exact Polynomial.aeval_algebraMap_apply ℂ x p
    | simp [Polynomial.aeval_algebraMap_apply]
  rw [hp, map_zero] at h1
  first
  | exact h1
  | simpa using h1

lemma alg_mul {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (a * b) := by
  first
  | exact ha.mul hb
  | exact (ha.isIntegral.mul hb.isIntegral).isAlgebraic

lemma I_alg : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval (0 : ℚ)) h
    simp at this
  · simp [Complex.I_sq]

lemma one_alg : IsAlgebraic ℚ (1 : ℂ) := by
  first
  | exact isAlgebraic_one
  | exact (isIntegral_one (R := ℚ) (A := ℂ)).isAlgebraic

lemma neg_one_alg : IsAlgebraic ℚ (-1 : ℂ) := by
  first
  | exact (isIntegral_one (R := ℚ) (A := ℂ)).neg.isAlgebraic
  | refine ⟨Polynomial.X + 1, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval (0 : ℚ)) h
      simp at this
    · simp

theorem main : Hypothesis → Result := by
  intro H
  constructor
  · intro hπ
    have hc : ((Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    obtain ⟨f, hfK, hf⟩ := H 1 (fun _ => (Real.pi : ℂ) * Complex.I) (linInd_single hc)
    refine transc_of_algIndep hf 0 (alg_of_mem_adjoin ?_ (hfK 0))
    intro x hx
    simp only [schanuelGens, Set.mem_union] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · show IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I)
      exact alg_mul (ofReal_alg hπ) I_alg
    · show IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * Complex.I))
      rw [Complex.exp_pi_mul_I]
      exact neg_one_alg
  · intro he
    obtain ⟨f, hfK, hf⟩ := H 1 (fun _ => (1 : ℂ)) (linInd_single one_ne_zero)
    refine transc_of_algIndep hf 0 (alg_of_mem_adjoin ?_ (hfK 0))
    intro x hx
    simp only [schanuelGens, Set.mem_union] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · show IsAlgebraic ℚ (1 : ℂ)
      exact one_alg
    · show IsAlgebraic ℚ (Complex.exp 1)
      have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, Complex.ofReal_one]
      rw [h1]
      exact ofReal_alg he
