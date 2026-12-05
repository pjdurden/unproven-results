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
/-- `ℚ(e, e^e)` has transcendence degree `2`: it contains two complex numbers that are
algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∃ f : Fin 2 → ℂ,
    (∀ i, f i ∈ IntermediateField.adjoin ℚ
      ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ)) ∧
    AlgebraicIndependent ℚ f

-- @@ Proof
theorem exp_one_not_rat (h : Hypothesis) (q : ℚ)
    (he : Complex.exp 1 = algebraMap ℚ ℂ q) : False := by
  have hli : LinearIndependent ℚ (![1] : Fin 1 → ℂ) := by
    rw [linearIndependent_unique_iff]
    exact one_ne_zero
  obtain ⟨f, hf, hind⟩ := h 1 ![1] hli
  have hsub : schanuelGens (![1] : Fin 1 → ℂ) ⊆
      ((⊥ : IntermediateField ℚ ℂ) : Set ℂ) := by
    intro x hx
    rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      show (1 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ)
      exact one_mem _
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      show Complex.exp 1 ∈ (⊥ : IntermediateField ℚ ℂ)
      rw [he]
      exact IntermediateField.algebraMap_mem _ q
  have h0 := IntermediateField.adjoin_le_iff.mpr hsub (hf 0)
  rw [IntermediateField.mem_bot] at h0
  obtain ⟨r, hr⟩ := h0
  exact hind.transcendental 0 (by rw [← hr]; exact isAlgebraic_algebraMap r)

theorem one_exp_linIndep (h : Hypothesis) :
    LinearIndependent ℚ (![1, Complex.exp 1] : Fin 2 → ℂ) := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  simp only [Rat.smul_def, mul_one] at hst
  by_cases ht : t = 0
  · subst ht
    refine ⟨?_, rfl⟩
    simpa using hst
  · exfalso
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have he : Complex.exp 1 = algebraMap ℚ ℂ (-s / t) := by
      first
        | rw [eq_ratCast]
        | simp only [eq_ratCast]
        | simp
      push_cast
      rw [eq_div_iff ht']
      linear_combination hst
    exact exp_one_not_rat h (-s / t) he

theorem main : Hypothesis → Result := by
  intro h
  obtain ⟨f, hf, hind⟩ := h 2 ![1, Complex.exp 1] (one_exp_linIndep h)
  have hmem : ∀ y ∈ ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ),
      y ∈ IntermediateField.adjoin ℚ
        ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ) :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hsub : schanuelGens (![1, Complex.exp 1] : Fin 2 → ℂ) ⊆
      (IntermediateField.adjoin ℚ
        ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ) : Set ℂ) := by
    intro x hx
    rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> fin_cases j
    · exact (IntermediateField.adjoin ℚ
        ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ)).one_mem
    · exact hmem _ (by simp)
    · exact hmem _ (by simp)
    · exact hmem _ (by simp)
  refine ⟨f, fun i => ?_, hind⟩
  exact (IntermediateField.adjoin_le_iff.mpr hsub) (hf i)
