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
/-- The exponential tower: `expTower 0 = 1` and `expTower (k+1) = exp (expTower k)`,
so `expTower 1 = e`, `expTower 2 = e^e`, `expTower 3 = e^(e^e)`, and so on. -/
def expTower : ℕ → ℂ
  | 0 => 1
  | (k + 1) => Complex.exp (expTower k)

/-- For every `n`, the numbers `e, e^e, e^(e^e), ...` (the first `n` nonconstant levels
of the exponential tower) are algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∀ n : ℕ, AlgebraicIndependent ℚ (fun i : Fin n => expTower (i.val + 1))

-- @@ Proof
theorem exists_div_of_mem_adjoin (S : Set ℂ) (x : ℂ) (hx : x ∈ IntermediateField.adjoin ℚ S) :
    ∃ a ∈ Algebra.adjoin ℚ S, ∃ b ∈ Algebra.adjoin ℚ S, a / b = x := by
  have hx' : x ∈ Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ S) := by
    exact hx
  obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.mp hx'
  have hsub : Subring.closure (Set.range (algebraMap ℚ ℂ) ∪ S) ≤
      (Algebra.adjoin ℚ S).toSubring := by
    rw [Subring.closure_le]
    rintro y (⟨q, rfl⟩ | hy)
    · exact Subalgebra.algebraMap_mem (Algebra.adjoin ℚ S) q
    · exact Algebra.subset_adjoin (R := ℚ) hy
  exact ⟨a, hsub ha, b, hsub hb, hab⟩

theorem linInd_cons_one {n : ℕ} (g : Fin n → ℂ) (hg : AlgebraicIndependent ℚ g) :
    LinearIndependent ℚ (Fin.cons (1 : ℂ) g : Fin (n + 1) → ℂ) := by
  have hli : LinearIndependent ℚ g := hg.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have hev : MvPolynomial.aeval g
      (MvPolynomial.C (c 0) + ∑ i, MvPolynomial.C (c i.succ) * MvPolynomial.X i :
        MvPolynomial (Fin n) ℚ) = c 0 • (1 : ℂ) + ∑ i, c i.succ • g i := by
    simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.smul_def, mul_one]
  have hP : MvPolynomial.aeval g
      (MvPolynomial.C (c 0) + ∑ i, MvPolynomial.C (c i.succ) * MvPolynomial.X i :
        MvPolynomial (Fin n) ℚ) = 0 := by
    rw [hev, hc]
  have hP0 : (MvPolynomial.C (c 0) + ∑ i, MvPolynomial.C (c i.succ) * MvPolynomial.X i :
      MvPolynomial (Fin n) ℚ) = 0 := hg (by rw [hP, map_zero])
  have c0 : c 0 = 0 := by
    have h2 := congrArg MvPolynomial.constantCoeff hP0
    simpa [map_sum] using h2
  have hrest : ∑ i, c i.succ • g i = 0 := by
    rw [c0, zero_smul, zero_add] at hc
    exact hc
  intro i
  refine Fin.cases c0 (fun j => hli (fun k => c k.succ) hrest j) i

theorem algIndep_of_mem_adjoin {m : ℕ} (h f : Fin m → ℂ) (hf : AlgebraicIndependent ℚ f)
    (hmem : ∀ i, f i ∈ IntermediateField.adjoin ℚ (Set.range h)) :
    AlgebraicIndependent ℚ h := by
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range h)
  let h' : Fin m → K := fun i => ⟨h i, IntermediateField.subset_adjoin ℚ (Set.range h) ⟨i, rfl⟩⟩
  let f' : Fin m → K := fun i => ⟨f i, hmem i⟩
  have hcomp : ∀ x : Fin m → K, (IntermediateField.val K).comp (MvPolynomial.aeval x) =
      MvPolynomial.aeval (fun i => (x i : ℂ)) := by
    intro x
    first
      | (rw [MvPolynomial.comp_aeval]; rfl)
      | (rw [MvPolynomial.comp_aeval]; done)
      | (apply MvPolynomial.algHom_ext; intro i
         simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl)
      | (apply MvPolynomial.algHom_ext; intro i; simp)
  have hcoe : ∀ (x : Fin m → K) (p : MvPolynomial (Fin m) ℚ),
      ((MvPolynomial.aeval x p : K) : ℂ) = MvPolynomial.aeval (fun i => (x i : ℂ)) p := by
    intro x p
    first
      | exact DFunLike.congr_fun (hcomp x) p
      | (rw [← hcomp x]; rfl)
      | (rw [← hcomp x]; simp)
  have hf' : AlgebraicIndependent ℚ f' := by
    intro p q hpq
    apply hf
    have e1 := hcoe f' p
    have e2 := hcoe f' q
    rw [hpq] at e1
    exact e1.symm.trans e2
  have himg : (IntermediateField.val K) '' Set.range h' = Set.range h := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨h' i, ⟨i, rfl⟩, rfl⟩
  have hmap : (Algebra.adjoin ℚ (Set.range h')).map (IntermediateField.val K) =
      Algebra.adjoin ℚ (Set.range h) := by
    first
      | rw [AlgHom.map_adjoin, himg]
      | rw [← Algebra.adjoin_image, himg]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range h')) K := by
    refine ⟨fun y => ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := exists_div_of_mem_adjoin (Set.range h) (y : ℂ) y.2
    rw [← hmap] at ha hb
    obtain ⟨a', ha', rfl⟩ := Subalgebra.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Subalgebra.mem_map.mp hb
    by_cases hb0 : b' = 0
    · have hy0 : y = 0 := by
        apply Subtype.ext
        rw [← hab, hb0]
        simp
      rw [hy0]
      exact isAlgebraic_zero
    · have hbK : (b' : ℂ) ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
      have e : (y : ℂ) = (a' : ℂ) / (b' : ℂ) := by
        first
          | exact hab.symm
          | simpa using hab.symm
      have key : ((b' * y - a' : K) : ℂ) = 0 := by
        have hc : ((b' * y - a' : K) : ℂ) = (b' : ℂ) * (y : ℂ) - (a' : ℂ) := by
          first
            | rfl
            | (push_cast; ring)
            | simp
        rw [hc, e]
        first
          | (field_simp; done)
          | (field_simp; ring)
          | simp [hbK]
      refine ⟨Polynomial.C (⟨b', hb'⟩ : Algebra.adjoin ℚ (Set.range h')) * Polynomial.X -
          Polynomial.C (⟨a', ha'⟩ : Algebra.adjoin ℚ (Set.range h')), ?_, ?_⟩
      · intro hp
        have e0 := congrArg (Polynomial.aeval (0 : K)) hp
        have e1 := congrArg (Polynomial.aeval (1 : K)) hp
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero,
          mul_zero, zero_sub, neg_eq_zero, mul_one] at e0 e1
        rw [e0, sub_zero] at e1
        apply hb0
        first
          | exact e1
          | simpa using e1
          | exact congrArg Subtype.val e1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        first
          | exact Subtype.ext key
          | (show b' * y - a' = 0; exact Subtype.ext key)
          | simpa using key
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg ℚ K := by
    first
      | exact hf'.cardinalMk_le_trdeg
      | exact AlgebraicIndependent.cardinalMk_le_trdeg hf'
      | simpa using hf'.lift_cardinalMk_le_trdeg
  have hleL : Cardinal.lift.{0} (Cardinal.mk (Fin m)) ≤
      Cardinal.lift.{0} (Algebra.trdeg ℚ K) := by
    simpa using hle
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range h')) K := halg
  have hbasis : IsTranscendenceBasis ℚ h' := by
    first
      | exact isTranscendenceBasis_of_le_trdeg_of_finite h' hle
      | exact Algebra.isTranscendenceBasis_of_le_trdeg_of_finite h' hle
      | exact isTranscendenceBasis_of_lift_le_trdeg_of_finite h' hleL
      | exact Algebra.isTranscendenceBasis_of_lift_le_trdeg_of_finite h' hleL
      | (refine isTranscendenceBasis_of_le_trdeg_of_finite (x := h') ?_
         first | exact hle | exact hleL | simpa using hle)
      | (refine isTranscendenceBasis_of_lift_le_trdeg_of_finite (x := h') ?_
         first | exact hleL | exact hle | simpa using hle)
      | (refine Algebra.isTranscendenceBasis_of_le_trdeg_of_finite (x := h') ?_
         first | exact hle | exact hleL | simpa using hle)
      | (refine Algebra.isTranscendenceBasis_of_lift_le_trdeg_of_finite (x := h') ?_
         first | exact hleL | exact hle | simpa using hle)
      | (refine isTranscendenceBasis_of_lift_le_trdeg_of_finite ?_
         first | exact hleL | exact hle | simpa using hle)
      | (refine isTranscendenceBasis_of_le_trdeg_of_finite _ ?_
         first | exact hle | exact hleL | simpa using hle)
      | (refine IsTranscendenceBasis.isTranscendenceBasis_of_le_trdeg_of_finite h' ?_
         first | exact hle | exact hleL | simpa using hle)
      | (refine AlgebraicIndependent.isTranscendenceBasis_of_le_trdeg_of_finite h' ?_
         first | exact hle | exact hleL | simpa using hle)
  have hh' : AlgebraicIndependent ℚ h' := hbasis.1
  intro p q hpq
  apply hh'
  apply Subtype.ext
  rw [hcoe h' p, hcoe h' q]
  exact hpq

theorem tower_indep (H : Hypothesis) : Result := by
  intro n
  induction n with
  | zero => exact algebraicIndependent_empty_type
  | succ n ih =>
    have hz : LinearIndependent ℚ (fun i : Fin (n + 1) => expTower i.val) := by
      have heq : (fun i : Fin (n + 1) => expTower i.val) =
          (Fin.cons (1 : ℂ) (fun i : Fin n => expTower (i.val + 1)) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl
      rw [heq]
      exact linInd_cons_one _ ih
    obtain ⟨f, hfmem, hf⟩ := H (n + 1) _ hz
    have hle : IntermediateField.adjoin ℚ (schanuelGens (fun i : Fin (n + 1) => expTower i.val))
        ≤ IntermediateField.adjoin ℚ
          (Set.range (fun i : Fin (n + 1) => expTower (i.val + 1))) := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [schanuelGens, Set.mem_union, Set.mem_range] at hx
      rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases j with ⟨k, hk⟩
        cases k with
        | zero => exact one_mem _
        | succ k =>
          exact IntermediateField.subset_adjoin ℚ
            (Set.range (fun i : Fin (n + 1) => expTower (i.val + 1))) ⟨⟨k, by omega⟩, rfl⟩
      · exact IntermediateField.subset_adjoin ℚ
          (Set.range (fun i : Fin (n + 1) => expTower (i.val + 1))) ⟨j, rfl⟩
    apply algIndep_of_mem_adjoin _ f hf
    intro i
    exact hle (hfmem i)

theorem main : Hypothesis → Result := fun H => tower_indep H
