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
/-- `log 2` and `log 3` are algebraically independent over `ℚ`. -/
def Result : Prop :=
  AlgebraicIndependent ℚ ![Real.log 2, Real.log 3]

-- @@ Proof
def logPair : Fin 2 → ℂ := ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]

lemma two_pow_eq_three_pow {m n : ℕ} (h : 2 ^ m = 3 ^ n) : m = 0 ∧ n = 0 := by
  have hm : m = 0 := by
    by_contra hm
    have h2 : 2 ∣ 3 ^ n := by
      rw [← h]
      exact dvd_pow_self 2 hm
    have h3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega
  subst hm
  refine ⟨rfl, ?_⟩
  by_contra hn
  have h3 : 3 ∣ 3 ^ n := dvd_pow_self 3 hn
  rw [← h] at h3
  norm_num at h3

lemma nat_log_two_three {a c : ℕ} (h : (a : ℝ) * Real.log 2 = c * Real.log 3) :
    a = 0 ∧ c = 0 := by
  have h1 : Real.log ((2 : ℝ) ^ a) = Real.log ((3 : ℝ) ^ c) := by
    rw [Real.log_pow, Real.log_pow]
    exact h
  have h2 : (2 : ℝ) ^ a = (3 : ℝ) ^ c :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h1
  have h3 : (2 : ℕ) ^ a = 3 ^ c := by exact_mod_cast h2
  exact two_pow_eq_three_pow h3

lemma int_log_two_three {p q : ℤ} (h : (p : ℝ) * Real.log 2 + q * Real.log 3 = 0) :
    p = 0 ∧ q = 0 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have key : ∀ k : ℤ, ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
    intro k
    simp
  have habs : ((p.natAbs : ℕ) : ℝ) * Real.log 2 = ((q.natAbs : ℕ) : ℝ) * Real.log 3 := by
    rw [key, key]
    have e : (p : ℝ) * Real.log 2 = -((q : ℝ) * Real.log 3) := by linarith
    have e2 := congrArg (fun x : ℝ => |x|) e
    simp only [abs_neg, abs_mul, abs_of_pos h2, abs_of_pos h3] at e2
    exact e2
  obtain ⟨hp, hq⟩ := nat_log_two_three habs
  exact ⟨Int.natAbs_eq_zero.mp hp, Int.natAbs_eq_zero.mp hq⟩

lemma rat_log_two_three {s t : ℚ} (h : (s : ℝ) * Real.log 2 + t * Real.log 3 = 0) :
    s = 0 ∧ t = 0 := by
  have hs : (s : ℝ) * s.den = s.num := by
    exact_mod_cast Rat.mul_den_eq_num s
  have ht : (t : ℝ) * t.den = t.num := by
    exact_mod_cast Rat.mul_den_eq_num t
  have hp : ((s.num * t.den : ℤ) : ℝ) * Real.log 2 + ((t.num * s.den : ℤ) : ℝ) * Real.log 3 = 0 := by
    have e : ((s.num * t.den : ℤ) : ℝ) * Real.log 2 + ((t.num * s.den : ℤ) : ℝ) * Real.log 3
        = ((s.den : ℝ) * t.den) * ((s : ℝ) * Real.log 2 + t * Real.log 3) := by
      push_cast
      rw [← hs, ← ht]
      ring
    rw [e, h, mul_zero]
  obtain ⟨h1, h2⟩ := int_log_two_three hp
  have hsd : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.den_nz
  have htd : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
  exact ⟨Rat.num_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right htd),
    Rat.num_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hsd)⟩

lemma linIndep_logPair : LinearIndependent ℚ logPair := by
  unfold logPair
  rw [LinearIndependent.pair_iff]
  intro s t hst
  apply rat_log_two_three
  have e2 : ((((s : ℝ) * Real.log 2 + t * Real.log 3 : ℝ)) : ℂ) = 0 := by
    rw [← hst]
    simp only [Rat.smul_def]
    push_cast
    ring
  exact Complex.ofReal_eq_zero.mp e2

lemma cexp_log_two : Complex.exp (Real.log 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

lemma cexp_log_three : Complex.exp (Real.log 3 : ℂ) = 3 := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

lemma hexp_logPair : ∀ i, ∃ q : ℚ, Complex.exp (logPair i) = algebraMap ℚ ℂ q := by
  intro i
  fin_cases i
  · refine ⟨2, ?_⟩
    show Complex.exp (Real.log 2 : ℂ) = algebraMap ℚ ℂ 2
    rw [cexp_log_two]
    simp
  · refine ⟨3, ?_⟩
    show Complex.exp (Real.log 3 : ℂ) = algebraMap ℚ ℂ 3
    rw [cexp_log_three]
    simp

lemma mem_gens_left {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : z i ∈ schanuelGens z :=
  Set.mem_union_left _ ⟨i, rfl⟩

lemma isAlgebraic_of_mem_adjoin {F E : Type*} [Field F] [Field E] [Algebra F E] (T : Set E) (a : E)
    (ha : a ∈ IntermediateField.adjoin F T) : IsAlgebraic (Algebra.adjoin F T) a := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp ha
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]
    exact isAlgebraic_zero
  · have hs' : (⟨s, hs⟩ : Algebra.adjoin F T) ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
    refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin F T) * Polynomial.X
      + Polynomial.C (-(⟨r, hr⟩ : Algebra.adjoin F T)), ?_, ?_⟩
    · intro h0
      have hd := Polynomial.degree_linear (b := -(⟨r, hr⟩ : Algebra.adjoin F T)) hs'
      rw [h0, Polynomial.degree_zero] at hd
      exact absurd hd (by decide)
    · rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, map_neg]
      show s * (r / s) + -r = 0
      have e3 : s * (r / s) = r := by
        rw [mul_comm]
        exact div_mul_cancel₀ r hs0
      rw [e3]
      ring

lemma card_le_trdeg_of_indep {K : Type} [Field K] [Algebra ℚ K] {n : ℕ} {g : Fin n → K}
    (hg : AlgebraicIndependent ℚ g) : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ K := by
  first
  | exact hg.cardinalMk_le_trdeg
  | simpa using hg.lift_cardinalMk_le_trdeg
  | exact AlgebraicIndependent.cardinalMk_le_trdeg hg
  | simpa using AlgebraicIndependent.lift_cardinalMk_le_trdeg hg

lemma isTB_of_spanning {K : Type} [Field K] [Algebra ℚ K] {n : ℕ} (y g : Fin n → K)
    [Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) K]
    (hg : AlgebraicIndependent ℚ g) : IsTranscendenceBasis ℚ y := by
  have h2 : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ K := card_le_trdeg_of_indep hg
  first
  | exact isTranscendenceBasis_of_le_trdeg_of_finite y h2
  | exact Algebra.isTranscendenceBasis_of_le_trdeg_of_finite y h2
  | exact AlgebraicIndependent.isTranscendenceBasis_of_le_trdeg_of_finite y h2
  | exact IsTranscendenceBasis.isTranscendenceBasis_of_le_trdeg_of_finite y h2
  | exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite y h2
  | exact isTranscendenceBasis_of_le_trdeg y h2
  | exact Algebra.isTranscendenceBasis_of_le_trdeg y h2
  | exact AlgebraicIndependent.isTranscendenceBasis_of_le_trdeg y h2
  | exact IsTranscendenceBasis.isTranscendenceBasis_of_le_trdeg y h2
  | exact isTranscendenceBasis_of_le_trdeg_of_finite (x := y) (by simpa using h2)
  | exact isTranscendenceBasis_of_lift_le_trdeg_of_finite (x := y) (by simpa using h2)
  | exact Algebra.isTranscendenceBasis_of_lift_le_trdeg_of_finite (x := y) (by simpa using h2)
  | exact AlgebraicIndependent.isTranscendenceBasis_of_lift_le_trdeg_of_finite (x := y)
      (by simpa using h2)
  | exact isTranscendenceBasis_of_le_trdeg y h2 (Cardinal.lt_aleph0_of_finite _)
  | exact Algebra.isTranscendenceBasis_of_le_trdeg y h2 (Cardinal.lt_aleph0_of_finite _)

lemma algIndep_of_gens {n : ℕ} {z : Fin n → ℂ}
    (hexp : ∀ i, ∃ q : ℚ, Complex.exp (z i) = algebraMap ℚ ℂ q)
    {f : Fin n → ℂ} (hfK : ∀ i, f i ∈ IntermediateField.adjoin ℚ (schanuelGens z))
    (hfi : AlgebraicIndependent ℚ f) : AlgebraicIndependent ℚ z := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (schanuelGens z)
  let y : Fin n → K := fun i => ⟨z i, IntermediateField.subset_adjoin ℚ _ (mem_gens_left z i)⟩
  let g : Fin n → K := fun i => ⟨f i, hfK i⟩
  have hg : AlgebraicIndependent ℚ g :=
    AlgebraicIndependent.of_comp (IntermediateField.val K) hfi
  have hS' : schanuelGens z ⊆ (IntermediateField.adjoin ℚ (Set.range z) : Set ℂ) := by
    intro x hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    · obtain ⟨q, hq⟩ := hexp i
      change Complex.exp (z i) ∈ (IntermediateField.adjoin ℚ (Set.range z) : Set ℂ)
      rw [hq]
      exact IntermediateField.algebraMap_mem _ q
  have hmap : (IntermediateField.adjoin ℚ (Set.range y)).map (IntermediateField.val K)
      = IntermediateField.adjoin ℚ (Set.range z) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hF : ∀ a : K, a ∈ IntermediateField.adjoin ℚ (Set.range y) := by
    intro a
    have ha : (a : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range z) :=
      (IntermediateField.adjoin_le_iff.mpr hS') a.2
    rw [← hmap, IntermediateField.mem_map] at ha
    obtain ⟨b, hb, hba⟩ := ha
    have hba' : b = a := Subtype.ext hba
    rw [← hba']
    exact hb
  haveI hAlg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) K :=
    ⟨fun a => isAlgebraic_of_mem_adjoin (Set.range y) a (hF a)⟩
  have hy : IsTranscendenceBasis ℚ y := isTB_of_spanning y g hg
  have hyi : AlgebraicIndependent ℚ y := hy.1
  have hz : AlgebraicIndependent ℚ ((IntermediateField.val K) ∘ y) :=
    hyi.map' (f := IntermediateField.val K) (fun a b h => Subtype.ext h)
  exact hz

theorem main : Hypothesis → Result := by
  intro hS
  obtain ⟨f, hfK, hfi⟩ := hS 2 logPair linIndep_logPair
  have hz : AlgebraicIndependent ℚ logPair := algIndep_of_gens hexp_logPair hfK hfi
  show AlgebraicIndependent ℚ ![Real.log 2, Real.log 3]
  apply AlgebraicIndependent.of_comp (Complex.ofRealHom.toRatAlgHom)
  convert hz using 1
  funext i
  fin_cases i <;> rfl
