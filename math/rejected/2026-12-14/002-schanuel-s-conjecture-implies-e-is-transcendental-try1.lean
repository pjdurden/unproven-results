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
/-- The number `e^{π²}` is transcendental over `ℚ`. -/
def Result : Prop := Transcendental ℚ (Complex.exp ((Real.pi : ℂ) ^ 2))

-- @@ Proof
/-- The pair `(π i, π²)`. -/
def zz : Fin 2 → ℂ := ![(Real.pi : ℂ) * Complex.I, (Real.pi : ℂ) ^ 2]

/-- The field `ℚ(π i, π², e^{π i}, e^{π²})`. -/
def TT : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (schanuelGens zz)

lemma pair_core (s t : ℚ)
    (h : s • ((Real.pi : ℂ) * Complex.I) + t • ((Real.pi : ℂ) ^ 2) = 0) :
    s = 0 ∧ t = 0 := by
  have h' : (s : ℂ) * ((Real.pi : ℂ) * Complex.I) + (t : ℂ) * ((Real.pi : ℂ) ^ 2) = 0 := by
    simpa only [Rat.smul_def] using h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp [pow_two, Real.pi_ne_zero] at hre him
  exact ⟨him, hre⟩

lemma zz_linIndep : LinearIndependent ℚ zz := by
  rw [show zz = ![(Real.pi : ℂ) * Complex.I, (Real.pi : ℂ) ^ 2] from rfl,
    LinearIndependent.pair_iff]
  exact fun s t h => pair_core s t h

lemma gens_cases (c : ℂ) (hc : c ∈ schanuelGens zz) :
    c = (Real.pi : ℂ) * Complex.I ∨ c = (Real.pi : ℂ) ^ 2 ∨ c = -1 ∨
      c = Complex.exp ((Real.pi : ℂ) ^ 2) := by
  simp only [schanuelGens, Set.mem_union, Set.mem_range] at hc
  rcases hc with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i <;> simp [zz, Complex.exp_pi_mul_I]

lemma isAlg_mem {K : Type} [Field K] [Algebra ℚ K] (B : Subalgebra ℚ K) {b : K}
    (hb : b ∈ B) : IsAlgebraic B b :=
  isAlgebraic_algebraMap (⟨b, hb⟩ : B)

lemma isAlg_add {K : Type} [Field K] [Algebra ℚ K] (B : Subalgebra ℚ K) {a b : K}
    (ha : IsAlgebraic B a) (hb : IsAlgebraic B b) : IsAlgebraic B (a + b) :=
  ha.add hb

lemma isAlg_mul {K : Type} [Field K] [Algebra ℚ K] (B : Subalgebra ℚ K) {a b : K}
    (ha : IsAlgebraic B a) (hb : IsAlgebraic B b) : IsAlgebraic B (a * b) :=
  ha.mul hb

lemma isAlg_inv {K : Type} [Field K] [Algebra ℚ K] (B : Subalgebra ℚ K) {a : K}
    (ha : IsAlgebraic B a) : IsAlgebraic B a⁻¹ :=
  ha.inv

/-- The elements of a field that are algebraic over a subalgebra form an intermediate field. -/
def algOver {K : Type} [Field K] [Algebra ℚ K] (B : Subalgebra ℚ K) : IntermediateField ℚ K where
  carrier := {a | IsAlgebraic B a}
  mul_mem' := fun ha hb => isAlg_mul B ha hb
  one_mem' := isAlg_mem B (one_mem B)
  add_mem' := fun ha hb => isAlg_add B ha hb
  zero_mem' := isAlg_mem B (zero_mem B)
  algebraMap_mem' := fun r => isAlg_mem B (B.algebraMap_mem r)
  inv_mem' := fun _ ha => isAlg_inv B ha

lemma trdeg_upper {K : Type} [Field K] [Algebra ℚ K] (x : K)
    (halg : ∀ a : K, IsAlgebraic (Algebra.adjoin ℚ ({x} : Set K)) a) :
    Algebra.trdeg ℚ K ≤ Cardinal.mk ({x} : Set K) := by
  have inst : Algebra.IsAlgebraic (Algebra.adjoin ℚ ({x} : Set K)) K := ⟨halg⟩
  have hF : FaithfulSMul ℚ K := by
    first
    | infer_instance
    | exact ⟨fun {m₁ m₂} h => (algebraMap ℚ K).injective
        (by simpa [Algebra.algebraMap_eq_smul_one] using h 1)⟩
  first
  | exact trdeg_le_cardinalMk
  | exact trdeg_le_cardinalMk (s := ({x} : Set K))
  | exact Algebra.trdeg_le_cardinalMk
  | exact Algebra.trdeg_le_cardinalMk (s := ({x} : Set K))
  | (obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s := ({x} : Set K))
     rw [← ht.cardinalMk_eq_trdeg]
     exact Cardinal.mk_le_mk_of_subset hts)
  | (obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) ({x} : Set K)
     rw [← ht.cardinalMk_eq_trdeg]
     exact Cardinal.mk_le_mk_of_subset hts)
  | (obtain ⟨t, hts, ht⟩ :=
       Algebra.exists_isTranscendenceBasis_subset (R := ℚ) (s := ({x} : Set K))
     rw [← ht.cardinalMk_eq_trdeg]
     exact Cardinal.mk_le_mk_of_subset hts)
  | (obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset ℚ ({x} : Set K)
     rw [← ht.cardinalMk_eq_trdeg]
     exact Cardinal.mk_le_mk_of_subset hts)

lemma trdeg_contra {K : Type} [Field K] [Algebra ℚ K] (x : K)
    (halg : ∀ a : K, IsAlgebraic (Algebra.adjoin ℚ ({x} : Set K)) a)
    (g : Fin 2 → K) (hg : AlgebraicIndependent ℚ g) : False := by
  have h1 := hg.cardinalMk_le_trdeg
  have h1' : ((2 : ℕ) : Cardinal.{0}) ≤ Algebra.trdeg ℚ K := by
    simpa using h1
  have h2 := trdeg_upper x halg
  rw [Cardinal.mk_singleton] at h2
  have h3 : ((2 : ℕ) : Cardinal.{0}) ≤ 1 := h1'.trans h2
  first
  | (simp at h3)
  | (norm_num at h3)
  | exact absurd (Nat.cast_le.mp (by simpa using h3) : (2 : ℕ) ≤ 1) (by norm_num)

theorem main : Hypothesis → Result := by
  intro hS
  show ¬ IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) ^ 2))
  intro hy
  obtain ⟨f, hf, hind⟩ := hS 2 zz zz_linIndep
  have hmem : (Real.pi : ℂ) * Complex.I ∈ TT :=
    IntermediateField.subset_adjoin ℚ (schanuelGens zz) (by
      simp only [schanuelGens, Set.mem_union, Set.mem_range]
      exact Or.inl ⟨0, rfl⟩)
  obtain ⟨e', he'⟩ : ∃ e' : TT, (e' : ℂ) = (Real.pi : ℂ) * Complex.I := ⟨⟨_, hmem⟩, rfl⟩
  have hx : e' ∈ Algebra.adjoin ℚ ({e'} : Set TT) :=
    Algebra.subset_adjoin (Set.mem_singleton e')
  have hQ : ∀ b : TT, IsIntegral ℚ (b : ℂ) →
      IsAlgebraic (Algebra.adjoin ℚ ({e'} : Set TT)) b := by
    intro b hb
    have h2 : IsIntegral ℚ b := by
      first
      | exact IntermediateField.isIntegral_iff.mpr hb
      | exact (isIntegral_algHom_iff (IntermediateField.val TT) Subtype.val_injective).mp hb
    have h3 : IsIntegral (Algebra.adjoin ℚ ({e'} : Set TT)) b := by
      first
      | exact h2.tower_top
      | exact IsIntegral.tower_top h2
    exact h3.isAlgebraic
  have v1 : ∀ b : TT, (b : ℂ) = (Real.pi : ℂ) * Complex.I →
      IsAlgebraic (Algebra.adjoin ℚ ({e'} : Set TT)) b := by
    intro b hb
    have hbe : b = e' := Subtype.ext (hb.trans he'.symm)
    rw [hbe]
    exact isAlg_mem _ hx
  have v2 : ∀ b : TT, (b : ℂ) = (Real.pi : ℂ) ^ 2 →
      IsAlgebraic (Algebra.adjoin ℚ ({e'} : Set TT)) b := by
    intro b hb
    have hcoe : ((-(e' * e') : TT) : ℂ) = -((e' : ℂ) * (e' : ℂ)) := by
      first
      | rfl
      | simp
      | (push_cast; ring)
    have hbe : b = -(e' * e') := by
      apply Subtype.ext
      rw [hb, hcoe, he']
      linear_combination (Real.pi : ℂ) ^ 2 * Complex.I_mul_I
    rw [hbe]
    exact isAlg_mem _ (neg_mem (mul_mem hx hx))
  have v3 : ∀ b : TT, (b : ℂ) = -1 →
      IsAlgebraic (Algebra.adjoin ℚ ({e'} : Set TT)) b := by
    intro b hb
    apply hQ
    rw [hb]
    first
    | exact isIntegral_one.neg
    | simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := -1))
  have v4 : ∀ b : TT, (b : ℂ) = Complex.exp ((Real.pi : ℂ) ^ 2) →
      IsAlgebraic (Algebra.adjoin ℚ ({e'} : Set TT)) b := by
    intro b hb
    apply hQ
    rw [hb]
    first
    | exact hy.isIntegral
    | exact isAlgebraic_iff_isIntegral.mp hy
  have hgen : ∀ c (hc : c ∈ schanuelGens zz),
      IsAlgebraic (Algebra.adjoin ℚ ({e'} : Set TT))
        (⟨c, IntermediateField.subset_adjoin ℚ (schanuelGens zz) hc⟩ : TT) := by
    intro c hc
    rcases gens_cases c hc with h | h | h | h
    · exact v1 _ h
    · exact v2 _ h
    · exact v3 _ h
    · exact v4 _ h
  have key : ∀ a : TT, IsAlgebraic (Algebra.adjoin ℚ ({e'} : Set TT)) a := by
    have hle : IntermediateField.adjoin ℚ (schanuelGens zz) ≤
        (algOver (Algebra.adjoin ℚ ({e'} : Set TT))).map (IntermediateField.val TT) := by
      rw [IntermediateField.adjoin_le_iff]
      intro c hc
      first
      | exact IntermediateField.mem_map.mpr
          ⟨⟨c, IntermediateField.subset_adjoin ℚ (schanuelGens zz) hc⟩, hgen c hc, rfl⟩
      | exact ⟨⟨c, IntermediateField.subset_adjoin ℚ (schanuelGens zz) hc⟩, hgen c hc, rfl⟩
    intro a
    have ha := hle a.2
    first
    | (obtain ⟨b, hb, hba⟩ := IntermediateField.mem_map.mp ha
       have hab : b = a := Subtype.ext hba
       subst hab
       exact hb)
    | (obtain ⟨b, hb, hba⟩ := ha
       have hab : b = a := Subtype.ext hba
       subst hab
       exact hb)
  have hind' : AlgebraicIndependent ℚ (fun i => (⟨f i, hf i⟩ : TT)) := by
    first
    | exact AlgebraicIndependent.of_comp (IntermediateField.val TT) hind
    | exact AlgebraicIndependent.of_comp (IntermediateField.val TT)
        (by simpa [Function.comp_def] using hind)
  exact trdeg_contra e' key _ hind'
