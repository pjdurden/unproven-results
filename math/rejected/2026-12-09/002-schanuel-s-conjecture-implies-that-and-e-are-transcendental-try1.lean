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
/-- `π` and `e`, viewed as complex numbers, are both transcendental over `ℚ`. -/
def Result : Prop :=
  Transcendental ℚ (Real.pi : ℂ) ∧ Transcendental ℚ (Complex.exp 1)

-- @@ Proof
theorem isAlgebraic_of_mem_adjoin {S : Set ℂ} (hS : ∀ s ∈ S, IsAlgebraic ℚ s) {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic ℚ x := by
  have hle : IntermediateField.adjoin ℚ S ≤ algebraicClosure ℚ ℂ := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    first
    | exact mem_algebraicClosure_iff.mpr (hS s hs)
    | exact mem_algebraicClosure_iff'.mpr (hS s hs).isIntegral
  first
  | exact mem_algebraicClosure_iff.mp (hle hx)
  | exact (mem_algebraicClosure_iff'.mp (hle hx)).isAlgebraic

theorem not_both_algebraic (h : Hypothesis) {z : ℂ} (hz : z ≠ 0)
    (hzalg : IsAlgebraic ℚ z) (hexp : IsAlgebraic ℚ (Complex.exp z)) : False := by
  have hlin : LinearIndependent ℚ (fun _ : Fin 1 => z) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [Fin.sum_univ_one, smul_eq_zero] at hg
    rcases hg with h0 | h0
    · exact h0
    · exact absurd h0 hz
  obtain ⟨f, hf, hind⟩ := h 1 (fun _ => z) hlin
  have htr : Transcendental ℚ (f 0) := by
    first
    | exact hind.transcendental 0
    | exact algebraicIndependent_unique_type_iff.mp hind
  refine htr (isAlgebraic_of_mem_adjoin ?_ (hf 0))
  intro s hs
  unfold schanuelGens at hs
  rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hzalg
  · exact hexp

theorem main : Hypothesis → Result := by
  intro h
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    · simp [Complex.I_sq]
  have hneg : IsAlgebraic ℚ (-1 : ℂ) := by
    refine ⟨Polynomial.X + 1, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    · simp
  have hone : IsAlgebraic ℚ (1 : ℂ) := by
    refine ⟨Polynomial.X - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    · simp
  constructor
  · intro hpi
    have hne : ((Real.pi : ℂ) * Complex.I) ≠ 0 := by
      first
      | exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
      | simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hprod : IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I) := by
      refine isAlgebraic_of_mem_adjoin (S := ({(Real.pi : ℂ), Complex.I} : Set ℂ)) ?_ ?_
      · intro s hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact hpi
        · exact hI
      · exact mul_mem (IntermediateField.subset_adjoin ℚ _ (by simp))
          (IntermediateField.subset_adjoin ℚ _ (by simp))
    have hexp : IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * Complex.I)) := by
      rw [Complex.exp_pi_mul_I]
      exact hneg
    exact not_both_algebraic h hne hprod hexp
  · intro he
    exact not_both_algebraic h one_ne_zero hone he
