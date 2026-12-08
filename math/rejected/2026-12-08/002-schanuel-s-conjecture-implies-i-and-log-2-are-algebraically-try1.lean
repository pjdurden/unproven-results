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
/-- `iπ` and `log 2` are algebraically independent over `ℚ`. -/
def Result : Prop :=
  AlgebraicIndependent ℚ ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)]

-- @@ Proof
theorem linIndep_Ipi_log2 :
    LinearIndependent ℚ ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hst' : (s : ℂ) * (Complex.I * (Real.pi : ℂ)) + (t : ℂ) * ((Real.log 2 : ℝ) : ℂ) = 0 := by
    rw [Rat.smul_def, Rat.smul_def] at hst; exact hst
  have key : (((t : ℝ) * Real.log 2 : ℝ) : ℂ) + (((s : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    linear_combination hst'
  have hre : (t : ℝ) * Real.log 2 = 0 := by
    have h := congrArg Complex.re key
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, mul_one,
      sub_self, add_zero] at h
    exact h
  have him : (s : ℝ) * Real.pi = 0 := by
    have h := congrArg Complex.im key
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, mul_one,
      add_zero, zero_add] at h
    exact h
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor
  · rcases mul_eq_zero.mp him with h | h
    · exact_mod_cast h
    · exact absurd h Real.pi_ne_zero
  · rcases mul_eq_zero.mp hre with h | h
    · exact_mod_cast h
    · exact absurd h hlog

theorem gens_le :
    IntermediateField.adjoin ℚ
        (schanuelGens ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)]) ≤
      IntermediateField.adjoin ℚ
        ({Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)} : Set ℂ) := by
  have hexp1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hexp2 : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 1 + 1 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0:ℝ) < 2)]; norm_num
  have hA : Complex.I * (Real.pi : ℂ) ∈ IntermediateField.adjoin ℚ
      ({Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hB : ((Real.log 2 : ℝ) : ℂ) ∈ IntermediateField.adjoin ℚ
      ({Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have key : ∀ x ∈ schanuelGens ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)],
      x ∈ IntermediateField.adjoin ℚ
        ({Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)} : Set ℂ) := by
    intro x hx
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · fin_cases i
      · exact hA
      · exact hB
    · fin_cases i
      · show Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ _
        rw [hexp1]; exact neg_mem (one_mem _)
      · show Complex.exp ((Real.log 2 : ℝ) : ℂ) ∈ _
        rw [hexp2]; exact add_mem (one_mem _) (one_mem _)
  exact IntermediateField.adjoin_le_iff.mpr key

theorem two_gen_exchange {E : Type} [Field E] [Algebra ℚ E] (s : Set E)
    (hs : IntermediateField.adjoin ℚ s = ⊤) (a b : E) (hsab : s ⊆ {a, b})
    (f : Fin 2 → E) (hf : AlgebraicIndependent ℚ f) :
    AlgebraicIndependent ℚ ![a, b] := by
  classical
  let T : IntermediateField ℚ E :=
    { carrier := {y | ∃ σ ∈ Algebra.adjoin ℚ s, ∃ ρ ∈ Algebra.adjoin ℚ s, σ ≠ 0 ∧ y * σ = ρ}
      mul_mem' := by
        intro x y hx hy
        obtain ⟨σ1, h1, ρ1, h1', hσ1, e1⟩ := hx
        obtain ⟨σ2, h2, ρ2, h2', hσ2, e2⟩ := hy
        exact ⟨σ1 * σ2, mul_mem h1 h2, ρ1 * ρ2, mul_mem h1' h2',
          mul_ne_zero hσ1 hσ2, by linear_combination (y * σ2) * e1 + ρ1 * e2⟩
      one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, mul_one 1⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨σ1, h1, ρ1, h1', hσ1, e1⟩ := hx
        obtain ⟨σ2, h2, ρ2, h2', hσ2, e2⟩ := hy
        exact ⟨σ1 * σ2, mul_mem h1 h2, ρ1 * σ2 + ρ2 * σ1,
          add_mem (mul_mem h1' h2) (mul_mem h2' h1), mul_ne_zero hσ1 hσ2,
          by linear_combination σ2 * e1 + σ1 * e2⟩
      zero_mem' := ⟨1, one_mem _, 0, zero_mem _, one_ne_zero, mul_one 0⟩
      algebraMap_mem' := fun q => ⟨1, one_mem _, algebraMap ℚ E q,
        Subalgebra.algebraMap_mem _ q, one_ne_zero, mul_one _⟩
      inv_mem' := by
        intro x hx
        obtain ⟨σ, h, ρ, h', hσ, e⟩ := hx
        by_cases hx0 : x = 0
        · refine ⟨1, one_mem _, 0, zero_mem _, one_ne_zero, ?_⟩
          rw [hx0, inv_zero, zero_mul]
        · refine ⟨ρ, h', σ, h, ?_, ?_⟩
          · rw [← e]; exact mul_ne_zero hx0 hσ
          · rw [← e, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul] }
  have hsT : s ⊆ (T : Set E) := by
    intro y hy
    exact ⟨1, one_mem _, y, Algebra.subset_adjoin hy, one_ne_zero, mul_one y⟩
  have hTtop : (⊤ : IntermediateField ℚ E) ≤ T := by
    rw [← hs]
    exact IntermediateField.adjoin_le_iff.mpr hsT
  have hall : ∀ y : E, ∃ σ ∈ Algebra.adjoin ℚ s, ∃ ρ ∈ Algebra.adjoin ℚ s,
      σ ≠ 0 ∧ y * σ = ρ :=
    fun y => hTtop IntermediateField.mem_top
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) E := by
    constructor
    intro y
    obtain ⟨σ, hσA, ρ, hρA, hσ, e⟩ := hall y
    refine ⟨Polynomial.C (⟨σ, hσA⟩ : Algebra.adjoin ℚ s) * Polynomial.X
      - Polynomial.C (⟨ρ, hρA⟩ : Algebra.adjoin ℚ s), ?_, ?_⟩
    · intro hp
      have h1 : (Polynomial.C (⟨σ, hσA⟩ : Algebra.adjoin ℚ s) * Polynomial.X
          - Polynomial.C (⟨ρ, hρA⟩ : Algebra.adjoin ℚ s)).coeff 1 = ⟨σ, hσA⟩ := by
        simp
      rw [hp, Polynomial.coeff_zero] at h1
      apply hσ
      have h2 := congrArg Subtype.val h1
      simpa using h2.symm
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
      show σ * y - ρ = 0
      rw [mul_comm, e, sub_self]
  obtain ⟨t, hts, ht⟩ : ∃ t ⊆ s, IsTranscendenceBasis ℚ ((↑) : t → E) :=
    exists_isTranscendenceBasis_subset s
  have hti : AlgebraicIndependent ℚ ((↑) : t → E) := ht.1
  have h1 : Cardinal.mk (Fin 2) ≤ Algebra.trdeg ℚ E := hf.cardinalMk_le_trdeg
  have h2 : Cardinal.mk t = Algebra.trdeg ℚ E := ht.cardinalMk_eq_trdeg
  by_contra hab
  have hx2 : ∀ x ∈ t, x = a ∨ x = b := by
    intro x hx
    have h0 := hsab (hts hx)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h0
  have hsing : ∃ c : E, t ⊆ {c} := by
    by_cases ha : a ∈ t
    · by_cases hb : b ∈ t
      · by_cases heq : a = b
        · refine ⟨a, fun x hx => ?_⟩
          rcases hx2 x hx with h | h
          · exact h
          · exact h.trans heq.symm
        · exfalso
          apply hab
          let g : Fin 2 → t := fun i => ⟨![a, b] i, by fin_cases i <;> simp [ha, hb]⟩
          have hg : Function.Injective g := by
            intro i j hij
            have hv : ((g i : t) : E) = ((g j : t) : E) := congrArg Subtype.val hij
            fin_cases i <;> fin_cases j <;>
              first
              | rfl
              | exact (heq hv).elim
              | exact (heq hv.symm).elim
          have := hti.comp g hg
          exact this
      · refine ⟨a, fun x hx => ?_⟩
        rcases hx2 x hx with h | h
        · exact h
        · exact (hb (h ▸ hx)).elim
    · refine ⟨b, fun x hx => ?_⟩
      rcases hx2 x hx with h | h
      · exact (ha (h ▸ hx)).elim
      · exact h
  obtain ⟨c, hc⟩ := hsing
  have h3 : Cardinal.mk t ≤ 1 := by
    calc Cardinal.mk t ≤ Cardinal.mk ({c} : Set E) := Cardinal.mk_le_mk_of_subset hc
      _ = 1 := Cardinal.mk_singleton c
  have h4 : Cardinal.mk (Fin 2) ≤ 1 := by
    calc Cardinal.mk (Fin 2) ≤ Algebra.trdeg ℚ E := h1
      _ = Cardinal.mk t := h2.symm
      _ ≤ 1 := h3
  rw [Cardinal.mk_fin] at h4
  have h5 : (2 : ℕ) ≤ 1 := by exact_mod_cast h4
  omega

theorem adjoin_preimage_top (S : Set ℂ) :
    IntermediateField.adjoin ℚ
      ((Subtype.val : IntermediateField.adjoin ℚ S → ℂ) ⁻¹' S) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hle : IntermediateField.adjoin ℚ S ≤
      (IntermediateField.adjoin ℚ
        ((Subtype.val : IntermediateField.adjoin ℚ S → ℂ) ⁻¹' S)).map
        (IntermediateField.adjoin ℚ S).val := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    exact ⟨⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩,
      IntermediateField.subset_adjoin ℚ _ hx, rfl⟩
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ IntermediateField.adjoin ℚ
      ((Subtype.val : IntermediateField.adjoin ℚ S → ℂ) ⁻¹' S),
      (IntermediateField.adjoin ℚ S).val x = (y : ℂ) := by
    first
    | exact hle y.2
    | exact (Set.mem_image _ _ _).mp
        (by rw [← IntermediateField.coe_map]; exact hle y.2)
  have hxy' : x = y := Subtype.ext hxy
  rw [← hxy']
  exact hx

theorem transfer (a b : ℂ) (f : Fin 2 → ℂ)
    (hf : ∀ i, f i ∈ IntermediateField.adjoin ℚ ({a, b} : Set ℂ))
    (hfi : AlgebraicIndependent ℚ f) : AlgebraicIndependent ℚ ![a, b] := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({a, b} : Set ℂ)
  have hs : IntermediateField.adjoin ℚ ((Subtype.val : K → ℂ) ⁻¹' ({a, b} : Set ℂ)) = ⊤ :=
    adjoin_preimage_top _
  let a' : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert a _)⟩
  let b' : K := ⟨b, IntermediateField.subset_adjoin ℚ _
    (Set.mem_insert_of_mem a (Set.mem_singleton b))⟩
  have hsab : (Subtype.val : K → ℂ) ⁻¹' ({a, b} : Set ℂ) ⊆ ({a', b'} : Set K) := by
    intro y hy
    have hy' : (y : ℂ) = a ∨ (y : ℂ) = b := by simpa using hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hy' with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  let f' : Fin 2 → K := fun i => ⟨f i, hf i⟩
  have hf' : AlgebraicIndependent ℚ f' := by
    first
    | exact AlgebraicIndependent.of_comp K.val hfi
    | exact AlgebraicIndependent.of_comp (x := f') K.val hfi
  have h := two_gen_exchange _ hs a' b' hsab f' hf'
  have h2 : AlgebraicIndependent ℚ (K.val ∘ ![a', b']) := by
    first
    | exact h.map' (fun x y hxy => Subtype.ext hxy)
    | exact AlgebraicIndependent.map' h (f := K.val) (fun x y hxy => Subtype.ext hxy)
  convert h2 using 1
  funext i
  fin_cases i <;> first | rfl | simp [a', b']

theorem main : Hypothesis → Result := by
  intro hH
  obtain ⟨f, hfK, hfind⟩ := hH 2 _ linIndep_Ipi_log2
  show AlgebraicIndependent ℚ ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)]
  exact transfer _ _ f (fun i => gens_le (hfK i)) hfind
