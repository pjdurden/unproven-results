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
/-- `e^e = exp (exp 1)` is transcendental over `ℚ`. -/
def Result : Prop :=
  Transcendental ℚ (Complex.exp (Complex.exp 1))

-- @@ Proof
/-- The copy of `T` inside the field `ℚ(T)`. -/
def preT (T : Set ℂ) : Set (IntermediateField.adjoin ℚ T) := {x | (x : ℂ) ∈ T}

theorem lift_mem_adjoin (T : Set ℂ) (r : ℂ) (hr : r ∈ Algebra.adjoin ℚ T) :
    ∃ r₀ ∈ Algebra.adjoin ℚ (preT T), ((r₀ : IntermediateField.adjoin ℚ T) : ℂ) = r := by
  have himg : (IntermediateField.val (IntermediateField.adjoin ℚ T)) '' (preT T) = T := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hy
      have hyL : y ∈ IntermediateField.adjoin ℚ T := IntermediateField.subset_adjoin ℚ T hy
      exact ⟨⟨y, hyL⟩, hy, rfl⟩
  rw [← himg, Algebra.adjoin_image] at hr
  obtain ⟨r₀, hr₀, hrr⟩ := Subalgebra.mem_map.mp hr
  exact ⟨r₀, hr₀, hrr⟩

theorem isAlg_over_preT (T : Set ℂ) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (preT T)) (IntermediateField.adjoin ℚ T) := by
  refine ⟨fun x => ?_⟩
  have hdiv : ∃ r ∈ Algebra.adjoin ℚ T, ∃ q ∈ Algebra.adjoin ℚ T, (x : ℂ) = r / q := by
    exact IntermediateField.mem_adjoin_iff_div.mp x.2
  obtain ⟨r, hr, q, hq, hxe⟩ := hdiv
  obtain ⟨r₀, hr₀, hr₀e⟩ := lift_mem_adjoin T r hr
  obtain ⟨q₀, hq₀, hq₀e⟩ := lift_mem_adjoin T q hq
  by_cases hq0 : q = 0
  · have hx0 : x = 0 := by
      apply Subtype.ext
      simp [hxe, hq0]
    rw [hx0]
    exact isAlgebraic_zero
  · have key : q₀ * x = r₀ := by
      apply Subtype.ext
      show (q₀ : ℂ) * (x : ℂ) = (r₀ : ℂ)
      rw [hq₀e, hr₀e, hxe]
      field_simp
    refine ⟨Polynomial.C (⟨q₀, hq₀⟩ : Algebra.adjoin ℚ (preT T)) * Polynomial.X
        - Polynomial.C (⟨r₀, hr₀⟩ : Algebra.adjoin ℚ (preT T)), ?_, ?_⟩
    · intro h0
      have e1 := congrArg (Polynomial.eval 1) h0
      have e0 := congrArg (Polynomial.eval 0) h0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero] at e1 e0
      have ha : (⟨q₀, hq₀⟩ : Algebra.adjoin ℚ (preT T)) = 0 := by
        linear_combination e1 - e0
      have hq₀0 : q₀ = 0 := by
        exact congrArg Subtype.val ha
      apply hq0
      rw [← hq₀e, hq₀0]
      rfl
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show q₀ * x - r₀ = 0
      rw [key, sub_self]

theorem alg_of_coe (L : IntermediateField ℚ ℂ) (x : L) (h : IsAlgebraic ℚ (x : ℂ)) :
    IsAlgebraic ℚ x := by
  exact IntermediateField.isAlgebraic_iff.mpr h

theorem card_bound (T U : Set ℂ) (hU : ∀ y ∈ T, y ∉ U → IsAlgebraic ℚ y)
    {n : ℕ} (f : Fin n → ℂ) (hfmem : ∀ i, f i ∈ IntermediateField.adjoin ℚ T)
    (hf : AlgebraicIndependent ℚ f) : (n : Cardinal) ≤ Cardinal.mk U := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (preT T)) (IntermediateField.adjoin ℚ T) :=
    isAlg_over_preT T
  have : FaithfulSMul ℚ (IntermediateField.adjoin ℚ T) := by
    first
    | infer_instance
    | exact (faithfulSMul_iff_algebraMap_injective ℚ _).mpr (algebraMap ℚ _).injective
  have hex : ∃ t ⊆ preT T,
      IsTranscendenceBasis ℚ ((↑) : t → IntermediateField.adjoin ℚ T) := by
    first
    | exact exists_isTranscendenceBasis_subset (R := ℚ) (preT T)
    | exact exists_isTranscendenceBasis_subset (preT T)
    | exact exists_isTranscendenceBasis_subset (R := ℚ) (s := preT T)
  obtain ⟨t, hts, ht⟩ := hex
  let g : Fin n → IntermediateField.adjoin ℚ T := fun i => ⟨f i, hfmem i⟩
  have hg : AlgebraicIndependent ℚ g := by
    first
    | exact AlgebraicIndependent.of_comp (IntermediateField.val _) hf
    | exact AlgebraicIndependent.of_comp (IntermediateField.adjoin ℚ T).val hf
    | (apply AlgebraicIndependent.of_comp (IntermediateField.val _); convert hf)
  have hnt : (n : Cardinal) ≤ Cardinal.mk t := by
    first
    | (have h1 := hg.lift_cardinalMk_le_trdeg
       have h2 := ht.cardinalMk_eq_trdeg
       simp only [Cardinal.lift_id, Cardinal.mk_fin] at h1
       rw [h2]
       exact h1)
    | (have h1 := hg.lift_cardinalMk_le_trdeg
       have h2 := ht.lift_cardinalMk_eq_trdeg
       simp only [Cardinal.lift_id, Cardinal.lift_uzero, Cardinal.mk_fin] at h1 h2
       rw [h2]
       exact h1)
    | (have h1 := hg.lift_cardinalMk_le_trdeg
       have h2 := ht.cardinalMk_eq_trdeg
       simp at h1
       rw [h2]
       exact h1)
  have hsub : ∀ x : t, ((x : IntermediateField.adjoin ℚ T) : ℂ) ∈ U := by
    intro x
    by_contra hxU
    have hxT : ((x : IntermediateField.adjoin ℚ T) : ℂ) ∈ T := hts x.2
    have halg : IsAlgebraic ℚ ((x : IntermediateField.adjoin ℚ T) : ℂ) := hU _ hxT hxU
    have hAlgL : IsAlgebraic ℚ (x : IntermediateField.adjoin ℚ T) :=
      alg_of_coe (IntermediateField.adjoin ℚ T) (x : IntermediateField.adjoin ℚ T) halg
    have htr : Transcendental ℚ (x : IntermediateField.adjoin ℚ T) := by
      first
      | exact ht.1.transcendental x
      | exact AlgebraicIndependent.transcendental ht.1 x
    exact htr hAlgL
  have h3 : Cardinal.mk t ≤ Cardinal.mk U := by
    refine Cardinal.mk_le_of_injective
      (f := fun x : t => (⟨((x : IntermediateField.adjoin ℚ T) : ℂ), hsub x⟩ : U)) ?_
    intro a b hab
    have hv := congrArg (fun u : U => (u : ℂ)) hab
    have h' : ((a : IntermediateField.adjoin ℚ T) : ℂ)
        = ((b : IntermediateField.adjoin ℚ T) : ℂ) := by
      first
      | exact hv
      | simpa using hv
    exact Subtype.ext (Subtype.ext h')
  exact hnt.trans h3

theorem e_transcendental (h : Hypothesis) : Transcendental ℚ (Complex.exp 1) := by
  have hS : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
      ∃ f : Fin n → ℂ, (∀ i, f i ∈ IntermediateField.adjoin ℚ (schanuelGens z)) ∧
        AlgebraicIndependent ℚ f := h
  show ¬ IsAlgebraic ℚ (Complex.exp 1)
  intro halg
  have hli : LinearIndependent ℚ ![(1:ℂ)] := by
    first
    | exact linearIndependent_unique_iff.mpr (by simp)
    | exact linearIndependent_unique _ (by simp)
  obtain ⟨f, hfmem, hf⟩ := hS 1 ![(1:ℂ)] hli
  have hU : ∀ y ∈ schanuelGens ![(1:ℂ)], y ∉ (∅ : Set ℂ) → IsAlgebraic ℚ y := by
    intro y hy _
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hy
    rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      first
      | (show IsAlgebraic ℚ (1:ℂ); exact isAlgebraic_one)
      | simpa using (isAlgebraic_one : IsAlgebraic ℚ (1:ℂ))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      first
      | (show IsAlgebraic ℚ (Complex.exp 1); exact halg)
      | simpa using halg
  have hb := card_bound _ _ hU f hfmem hf
  first
  | (rw [Cardinal.mk_emptyCollection] at hb
     have h10 : (1:ℕ) ≤ 0 := by exact_mod_cast hb
     omega)
  | simp at hb

theorem core_e (he : Transcendental ℚ (Complex.exp 1)) (s t : ℚ)
    (hst : (s : ℂ) + (t : ℂ) * Complex.exp 1 = 0) : s = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨?_, rfl⟩
    have hs : (s : ℂ) = 0 := by simpa using hst
    exact_mod_cast hs
  · exfalso
    have hne : Polynomial.C t * Polynomial.X + Polynomial.C s ≠ 0 := by
      intro h0
      have e1 := congrArg (Polynomial.eval 1) h0
      have e0 := congrArg (Polynomial.eval 0) h0
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero] at e1 e0
      apply ht
      linear_combination e1 - e0
    have hev : Polynomial.aeval (Complex.exp 1)
        (Polynomial.C t * Polynomial.X + Polynomial.C s) = 0 := by
      first
      | (simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
         linear_combination hst)
      | (simp
         linear_combination hst)
    exact he ⟨Polynomial.C t * Polynomial.X + Polynomial.C s, hne, hev⟩

theorem linIndep_one_e (he : Transcendental ℚ (Complex.exp 1)) :
    LinearIndependent ℚ ![(1:ℂ), Complex.exp 1] := by
  have conv : ∀ s t : ℚ, s • (1:ℂ) + t • Complex.exp 1 = 0 →
      (s : ℂ) + (t : ℂ) * Complex.exp 1 = 0 := by
    intro s t hst
    first
    | (rw [Rat.smul_def, Rat.smul_def, mul_one] at hst; exact hst)
    | simpa [Rat.smul_def] using hst
    | simpa [Algebra.smul_def] using hst
  first
  | (rw [LinearIndependent.pair_iff]
     intro s t hst
     exact core_e he s t (conv s t hst))
  | (rw [Fintype.linearIndependent_iff]
     intro g hg i
     have hc := core_e he (g 0) (g 1) (conv _ _ (by simpa [Fin.sum_univ_two] using hg))
     fin_cases i
     · exact hc.1
     · exact hc.2)

theorem main : Hypothesis → Result := by
  intro h
  have he := e_transcendental h
  have hS : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
      ∃ f : Fin n → ℂ, (∀ i, f i ∈ IntermediateField.adjoin ℚ (schanuelGens z)) ∧
        AlgebraicIndependent ℚ f := h
  show ¬ IsAlgebraic ℚ (Complex.exp (Complex.exp 1))
  intro hee
  obtain ⟨f, hfmem, hf⟩ := hS 2 ![(1:ℂ), Complex.exp 1] (linIndep_one_e he)
  have hA : ∀ i : Fin 2, (![(1:ℂ), Complex.exp 1] i) ∉ ({Complex.exp 1} : Set ℂ) →
      IsAlgebraic ℚ (![(1:ℂ), Complex.exp 1] i) := by
    rw [Fin.forall_fin_two]
    refine ⟨fun _ => ?_, fun hn => ?_⟩
    · first
      | (show IsAlgebraic ℚ (1:ℂ); exact isAlgebraic_one)
      | simpa using (isAlgebraic_one : IsAlgebraic ℚ (1:ℂ))
    · exfalso
      apply hn
      first
      | exact (rfl : Complex.exp 1 = Complex.exp 1)
      | simp
  have hB : ∀ i : Fin 2, Complex.exp (![(1:ℂ), Complex.exp 1] i) ∉ ({Complex.exp 1} : Set ℂ) →
      IsAlgebraic ℚ (Complex.exp (![(1:ℂ), Complex.exp 1] i)) := by
    rw [Fin.forall_fin_two]
    refine ⟨fun hn => ?_, fun _ => ?_⟩
    · exfalso
      apply hn
      first
      | exact (rfl : Complex.exp 1 = Complex.exp 1)
      | simp
    · first
      | (show IsAlgebraic ℚ (Complex.exp (Complex.exp 1)); exact hee)
      | simpa using hee
  have hU : ∀ y ∈ schanuelGens ![(1:ℂ), Complex.exp 1],
      y ∉ ({Complex.exp 1} : Set ℂ) → IsAlgebraic ℚ y := by
    intro y hy hyU
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hy
    rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hA i hyU
    · exact hB i hyU
  have hb := card_bound _ _ hU f hfmem hf
  first
  | (rw [Cardinal.mk_singleton] at hb
     have h21 : (2:ℕ) ≤ 1 := by exact_mod_cast hb
     omega)
  | simp at hb
  | norm_num at hb
