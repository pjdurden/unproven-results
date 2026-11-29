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
/-- The field `ℚ(e, e^e)` inside `ℂ`. -/
def eeField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ)

/-- `ℚ(e, e^e)` has transcendence degree at least `2` over `ℚ`,
i.e. `e` and `e^e` are algebraically independent. -/
def Result : Prop :=
  2 ≤ Algebra.trdeg ℚ eeField

-- @@ Proof
theorem exp_one_ne_smul_one (h : Hypothesis) (q : ℚ) : Complex.exp 1 ≠ q • (1 : ℂ) := by
  intro hq
  have hli : LinearIndependent ℚ (fun _ : Fin 1 => (1 : ℂ)) := by
    first
      | exact linearIndependent_unique_iff.mpr one_ne_zero
      | exact linearIndependent_unique_iff.mpr (by simp)
      | exact linearIndependent_unique _ one_ne_zero
      | exact linearIndependent_unique _ (by simp)
  obtain ⟨f, hf, hind⟩ := h 1 (fun _ => (1 : ℂ)) hli
  have hsub : IntermediateField.adjoin ℚ (schanuelGens (fun _ : Fin 1 => (1 : ℂ))) ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    unfold schanuelGens at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · show (1 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ)
      exact one_mem _
    · show Complex.exp 1 ∈ (⊥ : IntermediateField ℚ ℂ)
      rw [hq, IntermediateField.mem_bot]
      exact ⟨q, by simp [Algebra.smul_def]⟩
  have h0 := hsub (hf 0)
  rw [IntermediateField.mem_bot] at h0
  obtain ⟨r, hr⟩ := h0
  have ht : Transcendental ℚ (f 0) := by
    first
      | exact hind.transcendental 0
      | exact algebraicIndependent_unique_type_iff.mp hind
  rw [← hr] at ht
  exact ht (isAlgebraic_algebraMap r)

theorem li_one_e (h : Hypothesis) : LinearIndependent ℚ ![(1 : ℂ), Complex.exp 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ht : t = 0 := by
    by_contra ht
    apply exp_one_ne_smul_one h (-(t⁻¹ * s))
    have key : t • Complex.exp 1 = t • ((-(t⁻¹ * s)) • (1 : ℂ)) := by
      rw [smul_smul, mul_neg, ← mul_assoc, mul_inv_cancel₀ ht, one_mul, neg_smul,
        eq_neg_iff_add_eq_zero, add_comm]
      exact hst
    exact (smul_right_inj ht).mp key
  subst ht
  refine ⟨?_, rfl⟩
  rw [zero_smul, add_zero] at hst
  exact (smul_eq_zero.mp hst).resolve_right one_ne_zero

theorem mem_eeField (i : Fin 2) :
    ![(1 : ℂ), Complex.exp 1] i ∈ eeField ∧
      Complex.exp (![(1 : ℂ), Complex.exp 1] i) ∈ eeField := by
  fin_cases i <;> refine ⟨?_, ?_⟩
  · show (1 : ℂ) ∈ eeField
    exact one_mem _
  · show Complex.exp 1 ∈ eeField
    exact IntermediateField.subset_adjoin ℚ
      ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ) (by simp)
  · show Complex.exp 1 ∈ eeField
    exact IntermediateField.subset_adjoin ℚ
      ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ) (by simp)
  · show Complex.exp (Complex.exp 1) ∈ eeField
    exact IntermediateField.subset_adjoin ℚ
      ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ) (by simp)

theorem main : Hypothesis → Result := by
  intro h
  unfold Result
  obtain ⟨f, hf, hind⟩ := h 2 ![(1 : ℂ), Complex.exp 1] (li_one_e h)
  have hle : IntermediateField.adjoin ℚ (schanuelGens ![(1 : ℂ), Complex.exp 1]) ≤ eeField := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    unfold schanuelGens at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (mem_eeField i).1
    · exact (mem_eeField i).2
  let g : Fin 2 → eeField := fun i => ⟨f i, hle (hf i)⟩
  have hfg : (⇑(eeField.val) ∘ g) = f := funext fun i => rfl
  have hg : AlgebraicIndependent ℚ g :=
    AlgebraicIndependent.of_comp eeField.val (by rw [hfg]; exact hind)
  have hc := hg.cardinalMk_le_trdeg
  simpa using hc
