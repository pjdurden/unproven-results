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
/-- For any two distinct complex fixed points `z ≠ w` of the exponential map,
the field `ℚ(z, w)` has transcendence degree `2` over `ℚ`: it contains two
elements that are algebraically independent over `ℚ`. -/
def Result : Prop :=
  ∀ z w : ℂ, Complex.exp z = z → Complex.exp w = w → z ≠ w →
    ∃ f : Fin 2 → ℂ,
      (∀ i, f i ∈ IntermediateField.adjoin ℚ ({z, w} : Set ℂ)) ∧
      AlgebraicIndependent ℚ f

-- @@ Proof
lemma algebraMap_rat_eq_cast (r : ℚ) : algebraMap ℚ ℂ r = (r : ℂ) := by
  first
  | exact eq_ratCast _ r
  | rfl
  | simp

lemma fix_ne_zero (u : ℂ) (hu : Complex.exp u = u) : u ≠ 0 :=
  fun h => Complex.exp_ne_zero u (hu.trans h)

lemma fix_gens_eq (z w : ℂ) (hz : Complex.exp z = z) (hw : Complex.exp w = w) :
    schanuelGens ![z, w] = ({z, w} : Set ℂ) := by
  ext x
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [hz, hw]
  · rintro (rfl | rfl)
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp⟩

lemma fix_transcendental (H : Hypothesis) (u : ℂ) (hu : Complex.exp u = u) :
    ¬ IsAlgebraic ℚ u := by
  intro halg
  have hu0 : u ≠ 0 := fix_ne_zero u hu
  have hli : LinearIndependent ℚ ![u] := by
    first
    | exact linearIndependent_unique _ (by simpa using hu0)
    | exact (linearIndependent_unique_iff _).mpr (by simpa using hu0)
    | exact linearIndependent_unique_iff.mpr (by simpa using hu0)
  obtain ⟨f, hf, hind⟩ := H 1 ![u] hli
  have hS : ∀ x ∈ schanuelGens ![u], IsIntegral ℚ x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      simpa using halg.isIntegral
    · fin_cases i
      simpa [hu] using halg.isIntegral
  have hint : IsIntegral ℚ
      (⟨f 0, hf 0⟩ : IntermediateField.adjoin ℚ (schanuelGens ![u])) := by
    first
    | (haveI := IntermediateField.isAlgebraic_adjoin hS
       exact (Algebra.IsAlgebraic.isAlgebraic _).isIntegral)
    | (haveI : Finite (schanuelGens ![u]) :=
         ((Set.finite_range _).union (Set.finite_range _)).to_subtype
       haveI := IntermediateField.finiteDimensional_adjoin hS
       exact IsIntegral.of_finite ℚ _)
  have halg0 : IsAlgebraic ℚ (f 0) := by
    have h := (hint.map (IntermediateField.val _)).isAlgebraic
    first
    | exact h
    | simpa using h
  first
  | exact hind.transcendental 0 halg0
  | exact (algebraicIndependent_unique_type_iff.mp hind) (by simpa using halg0)

lemma alg_of_pow_eq (z : ℂ) (k : ℕ) (hk : 0 < k) (r : ℚ) (h : z ^ k = (r : ℂ)) :
    IsAlgebraic ℚ z := by
  have hne : (Polynomial.X ^ k - Polynomial.C r : Polynomial ℚ) ≠ 0 := by
    first
    | exact Polynomial.X_pow_sub_C_ne_zero hk r
    | (intro hP
       have h' := congrArg Polynomial.natDegree hP
       rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at h'
       omega)
  refine ⟨Polynomial.X ^ k - Polynomial.C r, hne, ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_rat_eq_cast, h, sub_self]

lemma alg_of_mul_pow_eq_one (z : ℂ) (k : ℕ) (hk : 0 < k) (r : ℚ) (hr : r ≠ 0)
    (h : (r : ℂ) * z ^ k = 1) : IsAlgebraic ℚ z := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  apply alg_of_pow_eq z k hk r⁻¹
  rw [Rat.cast_inv]
  calc z ^ k = (r : ℂ)⁻¹ * ((r : ℂ) * z ^ k) := by
        rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
    _ = (r : ℂ)⁻¹ := by rw [h, mul_one]

lemma fix_alg_of_ratio (z w : ℂ) (hz : Complex.exp z = z) (hw : Complex.exp w = w)
    (q : ℚ) (hq1 : q ≠ 1) (hq0 : q ≠ 0) (hwq : w = (q : ℂ) * z) :
    IsAlgebraic ℚ z := by
  have hz0 : z ≠ 0 := fix_ne_zero z hz
  have h1 : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
    have h := congrArg (fun r : ℚ => (r : ℂ)) (Rat.mul_den_eq_num q)
    push_cast at h
    exact h
  have hkey : (q.den : ℂ) * w = (q.num : ℂ) * z := by
    rw [hwq, ← h1]; ring
  have hexpw : Complex.exp ((q.den : ℂ) * w) = w ^ q.den := by
    rw [Complex.exp_nat_mul, hw]
  rcases Int.eq_nat_or_neg q.num with ⟨m, hm | hm⟩
  · have h2 : w ^ q.den = z ^ m := by
      rw [← hexpw, hkey, hm, Int.cast_natCast, Complex.exp_nat_mul, hz]
    have hdm : q.den ≠ m := by
      intro h
      apply hq1
      have h' := Rat.num_div_den q
      rw [hm, ← h] at h'
      rw [← h', Int.cast_natCast]
      exact div_self (Nat.cast_ne_zero.mpr q.den_nz)
    have h3 : ((q ^ q.den : ℚ) : ℂ) * z ^ q.den = z ^ m := by
      rw [Rat.cast_pow, ← mul_pow, ← hwq, h2]
    rcases lt_or_gt_of_ne hdm with hlt | hlt
    · apply alg_of_pow_eq z (m - q.den) (Nat.sub_pos_of_lt hlt) (q ^ q.den)
      have hsplit : z ^ q.den * z ^ (m - q.den) = z ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have h4 : z ^ q.den * (z ^ (m - q.den) - ((q ^ q.den : ℚ) : ℂ)) = 0 := by
        linear_combination hsplit - h3
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h (pow_ne_zero _ hz0)
      · exact sub_eq_zero.mp h
    · apply alg_of_mul_pow_eq_one z (q.den - m) (Nat.sub_pos_of_lt hlt) (q ^ q.den)
        (pow_ne_zero _ hq0)
      have hsplit : z ^ m * z ^ (q.den - m) = z ^ q.den := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have h4 : z ^ m * (((q ^ q.den : ℚ) : ℂ) * z ^ (q.den - m) - 1) = 0 := by
        linear_combination ((q ^ q.den : ℚ) : ℂ) * hsplit + h3
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h (pow_ne_zero _ hz0)
      · exact sub_eq_zero.mp h
  · have hsum : (q.den : ℂ) * w + (m : ℂ) * z = 0 := by
      rw [hkey, hm, Int.cast_neg, Int.cast_natCast]; ring
    have h2 : w ^ q.den * z ^ m = 1 := by
      have h := congrArg Complex.exp hsum
      rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, hw, hz,
        Complex.exp_zero] at h
      exact h
    have hpos : 0 < q.den + m := by
      have := q.den_nz
      omega
    apply alg_of_mul_pow_eq_one z (q.den + m) hpos (q ^ q.den) (pow_ne_zero _ hq0)
    rw [hwq, mul_pow] at h2
    rw [Rat.cast_pow, pow_add]
    linear_combination h2

lemma fix_linearIndependent (z w : ℂ) (hz : Complex.exp z = z) (hw : Complex.exp w = w)
    (hne : z ≠ w) (htr : ¬ IsAlgebraic ℚ z) :
    LinearIndependent ℚ ![z, w] := by
  have hz0 : z ≠ 0 := fix_ne_zero z hz
  have hw0 : w ≠ 0 := fix_ne_zero w hw
  rw [LinearIndependent.pair_iff]
  intro s t hst
  simp only [Rat.smul_def] at hst
  by_cases ht : t = 0
  · subst ht
    have h : (s : ℂ) * z = 0 := by simpa using hst
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨by exact_mod_cast h, rfl⟩
    · exact absurd h hz0
  · exfalso
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hwq : w = ((-s / t : ℚ) : ℂ) * z := by
      rw [Rat.cast_div, Rat.cast_neg, div_mul_eq_mul_div, eq_div_iff htc]
      linear_combination hst
    have hq1 : (-s / t : ℚ) ≠ 1 := by
      intro h1
      apply hne
      rw [hwq, h1, Rat.cast_one, one_mul]
    have hq0 : (-s / t : ℚ) ≠ 0 := by
      intro h0
      apply hw0
      rw [hwq, h0, Rat.cast_zero, zero_mul]
    exact htr (fix_alg_of_ratio z w hz hw _ hq1 hq0 hwq)

theorem main : Hypothesis → Result := by
  intro H z w hz hw hne
  have htr : ¬ IsAlgebraic ℚ z := fix_transcendental H z hz
  have hli := fix_linearIndependent z w hz hw hne htr
  obtain ⟨f, hf, hind⟩ := H 2 ![z, w] hli
  refine ⟨f, fun i => ?_, hind⟩
  have h := hf i
  rwa [fix_gens_eq z w hz hw] at h
