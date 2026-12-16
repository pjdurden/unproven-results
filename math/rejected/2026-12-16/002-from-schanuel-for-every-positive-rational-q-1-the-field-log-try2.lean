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
/-- The set `{log q, iπ}` inside `ℂ`, for a rational `q`. -/
def logPiSet (q : ℚ) : Set ℂ :=
  {((Real.log (q : ℝ) : ℝ) : ℂ), ((Real.pi : ℝ) : ℂ) * Complex.I}

/-- For every positive rational `q ≠ 1`, the field `ℚ(log q, iπ)` contains two numbers
that are algebraically independent over `ℚ`; equivalently, it has transcendence degree
`2` over `ℚ`, i.e. `log q` and `π` are algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∀ q : ℚ, 0 < q → q ≠ 1 →
    ∃ f : Fin 2 → ℂ,
      (∀ i, f i ∈ IntermediateField.adjoin ℚ (logPiSet q)) ∧
      AlgebraicIndependent ℚ f

-- @@ Proof
/-- The pair `(log q, iπ)`. -/
def zPair (q : ℚ) : Fin 2 → ℂ :=
  ![((Real.log (q : ℝ) : ℝ) : ℂ), ((Real.pi : ℝ) : ℂ) * Complex.I]

lemma zPair_zero (q : ℚ) : zPair q 0 = ((Real.log (q : ℝ) : ℝ) : ℂ) := by
  simp [zPair]

lemma zPair_one (q : ℚ) : zPair q 1 = ((Real.pi : ℝ) : ℂ) * Complex.I := by
  simp [zPair]

/-- `e^{log q} = q` for a positive rational `q`. -/
lemma exp_log_rat {q : ℚ} (hq : 0 < q) :
    Complex.exp (((Real.log (q : ℝ) : ℝ) : ℂ)) = (q : ℂ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [← Complex.ofReal_exp, Real.exp_log hqR]
  first
    | norm_cast
    | simp

lemma log_rat_ne_zero {q : ℚ} (hq : 0 < q) (hq1 : q ≠ 1) : Real.log (q : ℝ) ≠ 0 := by
  intro h
  apply hq1
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) = 1 := by
    rw [← Real.exp_log hqR, h, Real.exp_zero]
  exact_mod_cast h1

lemma rat_smul_complex (c : ℚ) (x : ℂ) : c • x = (c : ℂ) * x := by
  first
    | rw [Algebra.smul_def, eq_ratCast]
    | simp [Algebra.smul_def, eq_ratCast]
    | simp [Algebra.smul_def]

/-- `log q` and `iπ` are linearly independent over `ℚ`. -/
lemma linIndep_zPair {q : ℚ} (hq : 0 < q) (hq1 : q ≠ 1) :
    LinearIndependent ℚ (zPair q) := by
  have hlog : Real.log (q : ℝ) ≠ 0 := log_rat_ne_zero hq hq1
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two, zPair_zero, zPair_one, rat_smul_complex, rat_smul_complex] at hg
  rw [Complex.ext_iff] at hg
  obtain ⟨hre, him⟩ := hg
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
    mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub, add_zero, zero_add,
    neg_zero, sub_self] at hre him
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have h0 : ((g 0 : ℚ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp hre with h | h
      · exact h
      · exact absurd h hlog
    exact_mod_cast h0
  · have h1 : ((g 1 : ℚ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp him with h | h
      · exact h
      · exact absurd h Real.pi_ne_zero
    exact_mod_cast h1

/-- All four Schanuel generators for `(log q, iπ)` lie in `ℚ(log q, iπ)`. -/
lemma gens_subset {q : ℚ} (hq : 0 < q) :
    schanuelGens (zPair q) ⊆
      (↑(IntermediateField.adjoin ℚ (logPiSet q)) : Set ℂ) := by
  have hmem0 : ((Real.log (q : ℝ) : ℝ) : ℂ) ∈ IntermediateField.adjoin ℚ (logPiSet q) :=
    IntermediateField.subset_adjoin ℚ (logPiSet q) (by simp [logPiSet])
  have hmem1 : ((Real.pi : ℝ) : ℂ) * Complex.I ∈ IntermediateField.adjoin ℚ (logPiSet q) :=
    IntermediateField.subset_adjoin ℚ (logPiSet q) (by simp [logPiSet])
  have hmemq : ((q : ℂ)) ∈ IntermediateField.adjoin ℚ (logPiSet q) := by
    have h := (IntermediateField.adjoin ℚ (logPiSet q)).algebraMap_mem q
    first
      | rwa [eq_ratCast] at h
      | simpa using h
  have hmemneg : ((-1 : ℂ)) ∈ IntermediateField.adjoin ℚ (logPiSet q) :=
    neg_mem (one_mem _)
  have hz : ∀ j : Fin 2, zPair q j ∈ IntermediateField.adjoin ℚ (logPiSet q) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [zPair_zero]; exact hmem0
    · rw [zPair_one]; exact hmem1
  have hexp : ∀ j : Fin 2,
      Complex.exp (zPair q j) ∈ IntermediateField.adjoin ℚ (logPiSet q) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [zPair_zero, exp_log_rat hq]; exact hmemq
    · rw [zPair_one, Complex.exp_pi_mul_I]; exact hmemneg
  intro x hx
  simp only [schanuelGens, Set.mem_union, Set.mem_range] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hz i
  · exact hexp i

theorem main : Hypothesis → Result := by
  intro H q hq hq1
  obtain ⟨f, hf, hind⟩ := H 2 (zPair q) (linIndep_zPair hq hq1)
  refine ⟨f, fun i => ?_, hind⟩
  have hle : IntermediateField.adjoin ℚ (schanuelGens (zPair q)) ≤
      IntermediateField.adjoin ℚ (logPiSet q) :=
    IntermediateField.adjoin_le_iff.mpr (gens_subset hq)
  exact SetLike.le_def.mp hle (hf i)
