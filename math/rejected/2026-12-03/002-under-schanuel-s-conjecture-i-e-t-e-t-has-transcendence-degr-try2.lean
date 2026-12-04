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
/-- The generators `i, π, e, t, e^t`, viewed in `ℂ`. -/
def piExpGens (t : ℝ) : Set ℂ :=
  {Complex.I, (Real.pi : ℂ), Complex.exp 1, (t : ℂ), Complex.exp (t : ℂ)}

/-- The field `ℚ(i, π, e, t, e^t)` inside `ℂ`. -/
def piExpField (t : ℝ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (piExpGens t)

/-- For every irrational real `t`, the field `ℚ(i, π, e, t, e^t)` has transcendence
degree at least `3` over `ℚ`. -/
def Result : Prop :=
  ∀ t : ℝ, Irrational t → (3 : Cardinal) ≤ Algebra.trdeg ℚ (piExpField t)

-- @@ Proof
/-- The Schanuel input `(1, t, iπ)`. -/
def piZ (t : ℝ) : Fin 3 → ℂ := ![1, (t : ℂ), Complex.I * (Real.pi : ℂ)]

lemma piZ_linInd (t : ℝ) (ht : Irrational t) : LinearIndependent ℚ (piZ t) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have e0 : piZ t 0 = 1 := rfl
  have e1 : piZ t 1 = (t : ℂ) := rfl
  have e2 : piZ t 2 = Complex.I * (Real.pi : ℂ) := rfl
  rw [e0, e1, e2] at hg
  simp only [Rat.smul_def, Algebra.smul_def, eq_ratCast] at hg
  have h1 : (((g 0 : ℝ) + (g 1 : ℝ) * t : ℝ) : ℂ)
      + (((g 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    linear_combination hg
  have hre : (g 0 : ℝ) + (g 1 : ℝ) * t = 0 := by
    have := congrArg Complex.re h1
    simpa using this
  have him : (g 2 : ℝ) * Real.pi = 0 := by
    have := congrArg Complex.im h1
    simpa using this
  have hg2 : g 2 = 0 := by
    have h2 : (g 2 : ℝ) = 0 := by
      rcases mul_eq_zero.mp him with h | h
      · exact h
      · exact absurd h Real.pi_ne_zero
    exact_mod_cast h2
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hne' : (g 1 : ℝ) ≠ 0 := by exact_mod_cast hne
    exact ht ⟨-(g 0) / g 1, by
      push_cast
      rw [div_eq_iff hne']
      linear_combination -hre⟩
  have hg0 : g 0 = 0 := by
    rw [hg1] at hre
    simpa using hre
  intro i
  fin_cases i
  exacts [hg0, hg1, hg2]

lemma gens_sub (t : ℝ) : schanuelGens (piZ t) ⊆ (piExpField t : Set ℂ) := by
  have hsub : ∀ y ∈ piExpGens t, y ∈ piExpField t := fun y hy =>
    IntermediateField.subset_adjoin ℚ (piExpGens t) hy
  have hI : Complex.I ∈ piExpField t := hsub _ (by simp [piExpGens])
  have hpi : (Real.pi : ℂ) ∈ piExpField t := hsub _ (by simp [piExpGens])
  have he : Complex.exp 1 ∈ piExpField t := hsub _ (by simp [piExpGens])
  have htt : (t : ℂ) ∈ piExpField t := hsub _ (by simp [piExpGens])
  have het : Complex.exp (t : ℂ) ∈ piExpField t := hsub _ (by simp [piExpGens])
  intro x hx
  rw [schanuelGens, Set.mem_union] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · fin_cases i
    · show (1 : ℂ) ∈ piExpField t
      exact one_mem _
    · show (t : ℂ) ∈ piExpField t
      exact htt
    · show Complex.I * (Real.pi : ℂ) ∈ piExpField t
      exact mul_mem hI hpi
  · fin_cases i
    · show Complex.exp 1 ∈ piExpField t
      exact he
    · show Complex.exp (t : ℂ) ∈ piExpField t
      exact het
    · show Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ piExpField t
      rw [mul_comm, Complex.exp_pi_mul_I]
      exact neg_mem (one_mem _)

theorem main : Hypothesis → Result := by
  intro hS
  unfold Hypothesis at hS
  unfold Result
  intro t ht
  obtain ⟨f, hfmem, hfind⟩ := hS 3 (piZ t) (piZ_linInd t ht)
  have hle : IntermediateField.adjoin ℚ (schanuelGens (piZ t)) ≤ piExpField t :=
    IntermediateField.adjoin_le_iff.mpr (gens_sub t)
  let g : Fin 3 → piExpField t := fun i => ⟨f i, hle (hfmem i)⟩
  have hcomp : (⇑(piExpField t).val ∘ g) = f := by
    funext i
    rfl
  have hg : AlgebraicIndependent ℚ g := by
    apply AlgebraicIndependent.of_comp (piExpField t).val
    rw [hcomp]
    exact hfind
  have h := hg.cardinalMk_le_trdeg
  simpa using h
