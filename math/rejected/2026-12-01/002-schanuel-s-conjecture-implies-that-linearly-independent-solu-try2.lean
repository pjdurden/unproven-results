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
/-- If `z₁, …, zₙ` are `ℚ`-linearly independent complex numbers, each solving an equation
`e^{zᵢ} = Pᵢ(zᵢ)` with `Pᵢ` a rational polynomial (for example fixed points of `exp`),
then `z₁, …, zₙ` are algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (P : Fin n → Polynomial ℚ),
    (∀ i, Complex.exp (z i) = Polynomial.aeval (z i) (P i)) →
    LinearIndependent ℚ z → AlgebraicIndependent ℚ z

-- @@ Proof
/-- The generators `zᵢ`, viewed inside `ℚ(z₁, …, zₙ)`. -/
def genIncl {n : ℕ} (z : Fin n → ℂ) : Fin n → IntermediateField.adjoin ℚ (Set.range z) :=
  fun i => ⟨z i, IntermediateField.subset_adjoin ℚ (Set.range z) ⟨i, rfl⟩⟩

theorem gens_subset {n : ℕ} (z : Fin n → ℂ) (P : Fin n → Polynomial ℚ)
    (hP : ∀ i, Complex.exp (z i) = Polynomial.aeval (z i) (P i)) :
    schanuelGens z ⊆ (IntermediateField.adjoin ℚ (Set.range z) : Set ℂ) := by
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  · show Complex.exp (z i) ∈ (IntermediateField.adjoin ℚ (Set.range z) : Set ℂ)
    rw [hP i]
    have h1 : Polynomial.aeval (z i) (P i) ∈ Algebra.adjoin ℚ {z i} :=
      Polynomial.aeval_mem_adjoin_singleton ℚ (z i)
    have h2 : Algebra.adjoin ℚ {z i} ≤ Algebra.adjoin ℚ (Set.range z) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ (h2 h1)

theorem isAlg_gen {n : ℕ} (z : Fin n → ℂ) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (genIncl z)))
      (IntermediateField.adjoin ℚ (Set.range z)) := by
  have himg : Set.range z =
      (IntermediateField.adjoin ℚ (Set.range z)).val '' Set.range (genIncl z) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨genIncl z i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hlift : ∀ y ∈ Algebra.adjoin ℚ (Set.range z),
      ∃ y' ∈ Algebra.adjoin ℚ (Set.range (genIncl z)),
        (IntermediateField.adjoin ℚ (Set.range z)).val y' = y := by
    intro y hy
    rw [himg, Algebra.adjoin_image] at hy
    exact Subalgebra.mem_map.mp hy
  constructor
  intro x
  have hx : (x : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range z) := x.2
  rw [IntermediateField.mem_adjoin_iff_div] at hx
  obtain ⟨r, hr, s, hs, hrs⟩ := hx
  obtain ⟨r', hr', hr'eq⟩ := hlift r hr
  obtain ⟨s', hs', hs'eq⟩ := hlift s hs
  have hx' : x = r' / s' := by
    apply Subtype.ext
    show (x : ℂ) = (IntermediateField.adjoin ℚ (Set.range z)).val (r' / s')
    rw [map_div₀, hr'eq, hs'eq]
    exact hrs
  by_cases hs0 : s' = 0
  · rw [hx', hs0, div_zero]
    exact isAlgebraic_zero
  · have hs0' : (⟨s', hs'⟩ : Algebra.adjoin ℚ (Set.range (genIncl z))) ≠ 0 := by
      intro h
      apply hs0
      have := congrArg Subtype.val h
      simpa using this
    refine ⟨Polynomial.C (⟨s', hs'⟩ : Algebra.adjoin ℚ (Set.range (genIncl z))) * Polynomial.X
      - Polynomial.C ⟨r', hr'⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (Polynomial.eval 1) h
      have h0 := congrArg (Polynomial.eval 0) h
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero, mul_one, mul_zero, zero_sub,
        neg_eq_zero] at h0 h1
      rw [h0, sub_zero] at h1
      exact hs0' h1
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show s' * x - r' = 0
      rw [hx', mul_div_assoc', mul_comm s' r', mul_div_assoc, div_self hs0, mul_one, sub_self]

theorem basis_of_gen {n : ℕ} (z : Fin n → ℂ)
    (hle0 : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)))
    (hle1 : Cardinal.lift.{0, 0} (Cardinal.mk (Fin n)) ≤
      Cardinal.lift.{0, 0} (Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)))) :
    IsTranscendenceBasis ℚ (genIncl z) := by
  haveI := isAlg_gen z
  first
  | exact isTranscendenceBasis_of_le_trdeg_of_finite (genIncl z) hle0
  | exact isTranscendenceBasis_of_lift_le_trdeg_of_finite (genIncl z) hle1
  | exact isTranscendenceBasis_of_lift_le_trdeg_of_finite hle1
  | exact isTranscendenceBasis_of_le_trdeg (genIncl z) hle0
  | exact isTranscendenceBasis_of_lift_le_trdeg (genIncl z) hle1
  | exact isTranscendenceBasis_of_lift_le_trdeg hle1
  | exact AlgebraicIndependent.isTranscendenceBasis_of_le_trdeg_of_finite (genIncl z) hle0
  | exact AlgebraicIndependent.isTranscendenceBasis_of_lift_le_trdeg_of_finite (genIncl z) hle1
  | exact AlgebraicIndependent.isTranscendenceBasis_of_lift_le_trdeg_of_finite hle1
  | exact AlgebraicIndependent.isTranscendenceBasis_of_le_trdeg (genIncl z) hle0
  | exact AlgebraicIndependent.isTranscendenceBasis_of_lift_le_trdeg hle1
  | exact Algebra.isTranscendenceBasis_of_le_trdeg_of_finite (genIncl z) hle0
  | exact Algebra.isTranscendenceBasis_of_lift_le_trdeg_of_finite (genIncl z) hle1
  | exact IsTranscendenceBasis.isTranscendenceBasis_of_le_trdeg_of_finite (genIncl z) hle0
  | exact IsTranscendenceBasis.isTranscendenceBasis_of_lift_le_trdeg_of_finite (genIncl z) hle1
  | exact isTranscendenceBasis_of_le_trdeg_of_finite ℚ (genIncl z) hle0
  | exact isTranscendenceBasis_of_lift_le_trdeg_of_finite ℚ (genIncl z) hle1
  | exact isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) (x := genIncl z) hle0
  | exact isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := ℚ) (x := genIncl z) hle1
  | exact AlgebraicIndependent.isTranscendenceBasis_of_le_trdeg_of_finite
      (R := ℚ) (x := genIncl z) hle0
  | exact AlgebraicIndependent.isTranscendenceBasis_of_lift_le_trdeg_of_finite
      (R := ℚ) (x := genIncl z) hle1

theorem algInd_of_gen {n : ℕ} (z f : Fin n → ℂ)
    (hf : ∀ i, f i ∈ IntermediateField.adjoin ℚ (Set.range z))
    (hind : AlgebraicIndependent ℚ f) : AlgebraicIndependent ℚ z := by
  let f' : Fin n → IntermediateField.adjoin ℚ (Set.range z) := fun i => ⟨f i, hf i⟩
  have hcf : (⇑(IntermediateField.adjoin ℚ (Set.range z)).val ∘ f') = f := by
    funext i
    rfl
  have h1 : AlgebraicIndependent ℚ (⇑(IntermediateField.adjoin ℚ (Set.range z)).val ∘ f') := by
    rw [hcf]
    exact hind
  have hf' : AlgebraicIndependent ℚ f' := AlgebraicIndependent.of_comp _ h1
  have hle1 := hf'.lift_cardinalMk_le_trdeg
  have hle0 : Cardinal.mk (Fin n) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)) := by
    simpa only [Cardinal.lift_id, Cardinal.lift_uzero] using hle1
  have hb : IsTranscendenceBasis ℚ (genIncl z) := basis_of_gen z hle0 hle1
  have hinj : Function.Injective (IntermediateField.adjoin ℚ (Set.range z)).val :=
    Subtype.val_injective
  have h2 : AlgebraicIndependent ℚ
      (⇑(IntermediateField.adjoin ℚ (Set.range z)).val ∘ genIncl z) :=
    hb.1.map' hinj
  have hcz : (⇑(IntermediateField.adjoin ℚ (Set.range z)).val ∘ genIncl z) = z := by
    funext i
    rfl
  rw [hcz] at h2
  exact h2

theorem main : Hypothesis → Result := by
  intro hS n z P hP hlin
  obtain ⟨f, hf, hind⟩ := hS n z hlin
  have hle : IntermediateField.adjoin ℚ (schanuelGens z) ≤
      IntermediateField.adjoin ℚ (Set.range z) :=
    IntermediateField.adjoin_le_iff.mpr (gens_subset z P hP)
  exact algInd_of_gen z f (fun i => hle (hf i)) hind
