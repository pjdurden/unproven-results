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
/-- The exponential tower: `T 0 = 1`, `T (k+1) = exp (T k)`, so `T 1 = e`, `T 2 = e^e`, ... -/
def eTower : ℕ → ℂ
  | 0 => 1
  | k + 1 => Complex.exp (eTower k)

/-- For every `n`, the numbers `e, e^e, e^(e^e), ...` (the first `n` levels of the tower)
are algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∀ n : ℕ, AlgebraicIndependent ℚ (fun i : Fin n => eTower (i.val + 1))

-- @@ Proof
/-- The generators of `ℚ(w)` viewed as elements of `ℚ(w)`. -/
def gen {n : ℕ} (w : Fin n → ℂ) (i : Fin n) : IntermediateField.adjoin ℚ (Set.range w) :=
  ⟨w i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem gen_isAlgebraic {n : ℕ} (w : Fin n → ℂ) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (gen w)))
      (IntermediateField.adjoin ℚ (Set.range w)) := by
  have himg : (IntermediateField.val (IntermediateField.adjoin ℚ (Set.range w))) ''
      Set.range (gen w) = Set.range w := by
    ext x; simp [gen]
  have hmap : (Algebra.adjoin ℚ (Set.range (gen w))).map
      (IntermediateField.val (IntermediateField.adjoin ℚ (Set.range w))) =
      Algebra.adjoin ℚ (Set.range w) := by
    rw [AlgHom.map_adjoin, himg]
  have hlift : ∀ r ∈ Algebra.adjoin ℚ (Set.range w),
      ∃ r' ∈ Algebra.adjoin ℚ (Set.range (gen w)), (r' : ℂ) = r := by
    intro r hr
    rw [← hmap] at hr
    obtain ⟨r', hr', hrr⟩ := Subalgebra.mem_map.1 hr
    exact ⟨r', hr', hrr⟩
  refine ⟨fun y => ?_⟩
  obtain ⟨r, hr, s, hs, hy⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
  obtain ⟨r', hr', rfl⟩ := hlift r hr
  obtain ⟨s', hs', rfl⟩ := hlift s hs
  have hyK : y = r' / s' := Subtype.ext (by simpa using hy)
  by_cases hs0 : s' = 0
  · rw [hyK, hs0, div_zero]
    exact isAlgebraic_zero
  · have hsB : (⟨s', hs'⟩ : Algebra.adjoin ℚ (Set.range (gen w))) ≠ 0 := by
      intro h
      apply hs0
      have h2 := congrArg Subtype.val h
      simpa using h2
    refine ⟨Polynomial.C (⟨s', hs'⟩ : Algebra.adjoin ℚ (Set.range (gen w))) * Polynomial.X
        - Polynomial.C (⟨r', hr'⟩ : Algebra.adjoin ℚ (Set.range (gen w))), ?_, ?_⟩
    · intro h
      have hr0 : (⟨r', hr'⟩ : Algebra.adjoin ℚ (Set.range (gen w))) = 0 := by
        have h0 := congrArg (Polynomial.eval 0) h
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_zero, zero_sub, Polynomial.eval_zero, neg_eq_zero] at h0
        exact h0
      rw [hr0, map_zero, sub_zero] at h
      rcases mul_eq_zero.1 h with h2 | h2
      · exact hsB (Polynomial.C_eq_zero.1 h2)
      · exact Polynomial.X_ne_zero h2
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
      change s' * y - r' = 0
      rw [hyK]
      first
        | (field_simp; done)
        | (field_simp; ring)

open Cardinal Algebra AlgebraicIndependent IsTranscendenceBasis in
/-- A finite family over which `K` is algebraic, of size at most `trdeg K`, is
algebraically independent. -/
theorem indep_of_span {K : Type} [Field K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K)
    [Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K]
    (h : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ K) : AlgebraicIndependent ℚ x := by
  have hb : IsTranscendenceBasis ℚ x := by
    first
      | exact isTranscendenceBasis_of_le_trdeg_of_finite x h
      | exact AlgebraicIndependent.isTranscendenceBasis_of_le_trdeg_of_finite x h
      | exact Algebra.isTranscendenceBasis_of_le_trdeg_of_finite x h
      | exact IsTranscendenceBasis.isTranscendenceBasis_of_le_trdeg_of_finite x h
      | exact isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) x h
      | exact isTranscendenceBasis_of_le_trdeg_of_finite ℚ x h
      | exact isTranscendenceBasis_of_le_trdeg_of_finite (x := x) h
      | exact isTranscendenceBasis_of_lift_le_trdeg_of_finite (x := x) (by simpa using h)
      | exact isTranscendenceBasis_of_lift_le_trdeg_of_finite x (by simpa using h)
      | exact AlgebraicIndependent.isTranscendenceBasis_of_lift_le_trdeg_of_finite x
          (by simpa using h)
      | exact Algebra.isTranscendenceBasis_of_lift_le_trdeg_of_finite x (by simpa using h)
      | exact isTranscendenceBasis_of_le_trdeg x h
      | exact isTranscendenceBasis_of_le_trdeg (x := x) h
      | (apply isTranscendenceBasis_of_le_trdeg_of_finite <;>
          first | assumption | infer_instance | (simpa using h))
  first
    | exact hb.1
    | exact hb.algebraicIndependent

/-- If `ℚ(w₁,…,w_N)` contains `N` algebraically independent elements, then the
generators themselves are algebraically independent. -/
theorem algIndep_of_mem_adjoin {n : ℕ} (w f : Fin n → ℂ)
    (hf : ∀ i, f i ∈ IntermediateField.adjoin ℚ (Set.range w))
    (hind : AlgebraicIndependent ℚ f) : AlgebraicIndependent ℚ w := by
  let f' : Fin n → IntermediateField.adjoin ℚ (Set.range w) := fun i => ⟨f i, hf i⟩
  have hcf : (MvPolynomial.aeval f : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℂ) =
      (IntermediateField.val _).comp (MvPolynomial.aeval f') := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f']
  have hcw : (MvPolynomial.aeval w : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℂ) =
      (IntermediateField.val _).comp (MvPolynomial.aeval (gen w)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [gen]
  have hf' : AlgebraicIndependent ℚ f' := by
    rw [algebraicIndependent_iff_injective_aeval]
    have h := (algebraicIndependent_iff_injective_aeval).1 hind
    rw [hcf, AlgHom.coe_comp] at h
    exact h.of_comp
  have h1 := hf'.cardinalMk_le_trdeg
  have inst : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (gen w)))
      (IntermediateField.adjoin ℚ (Set.range w)) := gen_isAlgebraic w
  have hw' : AlgebraicIndependent ℚ (gen w) := indep_of_span (gen w) h1
  rw [algebraicIndependent_iff_injective_aeval, hcw, AlgHom.coe_comp]
  have h2 := (algebraicIndependent_iff_injective_aeval).1 hw'
  refine Function.Injective.comp ?_ h2
  exact fun a b h => Subtype.ext h

/-- `1, t₁, …, t_m` are `ℚ`-linearly independent when the `tᵢ` are algebraically independent. -/
theorem linInd_cons {m : ℕ} (t : Fin m → ℂ) (ht : AlgebraicIndependent ℚ t) :
    LinearIndependent ℚ (Fin.cons (1 : ℂ) t : Fin (m + 1) → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ] at hg
  have e1 : algebraMap ℚ ℂ (g 0) = g 0 • (1 : ℂ) := by rw [Algebra.smul_def, mul_one]
  have e2 : ∀ i : Fin m, MvPolynomial.aeval t
      (MvPolynomial.C (g i.succ) * MvPolynomial.X i : MvPolynomial (Fin m) ℚ) =
        g i.succ • t i := by
    intro i
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]
  have hP : MvPolynomial.aeval t
      (MvPolynomial.C (g 0) + ∑ i : Fin m, MvPolynomial.C (g i.succ) * MvPolynomial.X i :
        MvPolynomial (Fin m) ℚ) =
      MvPolynomial.aeval t (0 : MvPolynomial (Fin m) ℚ) := by
    rw [map_add, map_sum, map_zero, MvPolynomial.aeval_C, e1,
      Finset.sum_congr rfl (fun i _ => e2 i), hg]
  have h0 : g 0 = 0 := by
    have h00 := congrArg MvPolynomial.constantCoeff
      ((algebraicIndependent_iff_injective_aeval.1 ht) hP)
    simpa using h00
  have hrest : ∑ i : Fin m, g i.succ • t i = 0 := by
    rw [h0, zero_smul, zero_add] at hg
    exact hg
  have hli := Fintype.linearIndependent_iff.1 ht.linearIndependent (fun i => g i.succ) hrest
  intro i
  exact Fin.cases h0 (fun j => hli j) i

theorem main : Hypothesis → Result := by
  intro H n
  induction n with
  | zero => exact algebraicIndependent_empty_type
  | succ m ih =>
    let z : Fin (m + 1) → ℂ := fun i => eTower i.val
    let w : Fin (m + 1) → ℂ := fun i => eTower (i.val + 1)
    have hz : z = (Fin.cons (1 : ℂ) (fun i : Fin m => eTower (i.val + 1)) : Fin (m + 1) → ℂ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [z, eTower]
      · simp [z]
    have hlin : LinearIndependent ℚ z := by
      rw [hz]
      exact linInd_cons _ ih
    obtain ⟨f, hf, hind⟩ := H (m + 1) z hlin
    have hle : IntermediateField.adjoin ℚ (schanuelGens z) ≤
        IntermediateField.adjoin ℚ (Set.range w) := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [schanuelGens, Set.mem_union, Set.mem_range] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · have h0 : z 0 = 1 := by simp [z, eTower]
          rw [h0]
          exact one_mem _
        · exact IntermediateField.subset_adjoin ℚ _ ⟨j.castSucc, by simp [w, z]⟩
      · exact IntermediateField.subset_adjoin ℚ _ ⟨i, by simp [w, z, eTower]⟩
    exact algIndep_of_mem_adjoin w f (fun i => hle (hf i)) hind
