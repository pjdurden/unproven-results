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
/-- Any two distinct complex solutions of `exp z = z` generate a subfield of `ℂ`
of transcendence degree at least 2 over `ℚ`. -/
def Result : Prop :=
  ∀ z w : ℂ, Complex.exp z = z → Complex.exp w = w → z ≠ w →
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({z, w} : Set ℂ))

-- @@ Proof
lemma exp_eq_self_ne_zero (z : ℂ) (hz : Complex.exp z = z) : z ≠ 0 := by
  intro h
  rw [h, Complex.exp_zero] at hz
  exact one_ne_zero hz

lemma exp_int_mul' (x : ℂ) (n : ℤ) : Complex.exp (n * x) = Complex.exp x ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [Int.cast_natCast, Complex.exp_nat_mul, zpow_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, Complex.exp_neg, Complex.exp_nat_mul,
      zpow_neg, zpow_natCast]

lemma qsmul_eq (s : ℚ) (x : ℂ) : s • x = (s : ℂ) * x := by
  exact Rat.smul_def s x

lemma pow_alg (z : ℂ) (m : ℕ) (c : ℚ) (hm : m ≠ 0) (h : z ^ m = (c : ℂ)) :
    IsAlgebraic ℚ z := by
  refine ⟨Polynomial.X ^ m - Polynomial.C c,
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) c, ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [h, eq_ratCast (algebraMap ℚ ℂ) c, sub_self]

lemma zpow_alg (z : ℂ) (k : ℤ) (c : ℚ) (hk : k ≠ 0) (h : z ^ k = (c : ℂ)) :
    IsAlgebraic ℚ z := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by exact_mod_cast hk
    rw [zpow_natCast] at h
    exact pow_alg z m c hm h
  · have hm : m ≠ 0 := by
      intro h0
      apply hk
      simp [h0]
    rw [zpow_neg, zpow_natCast] at h
    refine pow_alg z m c⁻¹ hm ?_
    rw [Rat.cast_inv, ← h, inv_inv]

lemma alg_of_rel (z w : ℂ) (q : ℚ) (hz : Complex.exp z = z) (hw : Complex.exp w = w)
    (hz0 : z ≠ 0) (hq : w = (q : ℂ) * z) (hq1 : q ≠ 1) : IsAlgebraic ℚ z := by
  have hb : (q.den : ℂ) ≠ 0 := by
    exact_mod_cast q.den_nz
  have hrel : (q.den : ℂ) * w = (q.num : ℂ) * z := by
    rw [hq, Rat.cast_def]
    field_simp
  have hza : z ^ q.num = w ^ q.den := by
    have h1 := congrArg Complex.exp hrel
    rw [Complex.exp_nat_mul, exp_int_mul', hz, hw] at h1
    exact h1.symm
  have hk : z ^ (q.num - (q.den : ℤ)) = ((q ^ q.den : ℚ) : ℂ) := by
    rw [zpow_sub₀ hz0, zpow_natCast, hza, hq, mul_pow, mul_div_assoc,
      div_self (pow_ne_zero _ hz0), mul_one]
    exact (Rat.cast_pow q q.den).symm
  have hk0 : q.num - (q.den : ℤ) ≠ 0 := by
    intro h
    have h1 : q.num = (q.den : ℤ) := by omega
    have hd : (q.den : ℚ) ≠ 0 := by
      exact_mod_cast q.den_nz
    apply hq1
    rw [← Rat.num_div_den q, h1, Int.cast_natCast]
    exact div_self hd
  exact zpow_alg z _ (q ^ q.den) hk0 hk

lemma gens_alg {n : ℕ} (z : Fin n → ℂ) (h1 : ∀ i, IsAlgebraic ℚ (z i))
    (h2 : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) :
    ∀ x ∈ schanuelGens z, IsAlgebraic ℚ x := by
  intro x hx
  rcases (Set.mem_union _ _ _).mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h1 i
  · exact h2 i

lemma alg_of_mem {S : Set ℂ} (hS : ∀ x ∈ S, IsAlgebraic ℚ x) {y : ℂ}
    (hy : y ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic ℚ y := by
  have hle : IntermediateField.adjoin ℚ S ≤ algebraicClosure ℚ ℂ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    first
    | exact mem_algebraicClosure_iff.mpr (hS x hx)
    | exact mem_algebraicClosure_iff'.mpr (hS x hx).isIntegral
    | exact (hS x hx).isIntegral
  have hm := hle hy
  first
  | exact mem_algebraicClosure_iff.mp hm
  | exact (mem_algebraicClosure_iff'.mp hm).isAlgebraic
  | exact hm.isAlgebraic

lemma not_alg_of_exp_eq (H : Hypothesis) (z : ℂ) (hz : Complex.exp z = z) :
    ¬ IsAlgebraic ℚ z := by
  intro halg
  have hz0 := exp_eq_self_ne_zero z hz
  have hli : LinearIndependent ℚ (fun _ : Fin 1 => z) := by
    first
    | exact linearIndependent_unique _ hz0
    | exact linearIndependent_unique_iff.mpr hz0
  obtain ⟨f, hf, hind⟩ := H 1 (fun _ => z) hli
  have hS := gens_alg (fun _ : Fin 1 => z) (fun _ => halg)
    (fun _ => by
      show IsAlgebraic ℚ (Complex.exp z)
      rw [hz]
      exact halg)
  have h0 : IsAlgebraic ℚ (f 0) := alg_of_mem hS (hf 0)
  have ht : Transcendental ℚ (f 0) := by
    first
    | exact hind.transcendental 0
    | exact algebraicIndependent_unique_type_iff.mp hind
  exact ht h0

theorem main : Hypothesis → Result := by
  intro H z w hz hw hzw
  have hz0 := exp_eq_self_ne_zero z hz
  have htz := not_alg_of_exp_eq H z hz
  have hli : LinearIndependent ℚ ![z, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_contra hne
    have hst' : (s : ℂ) * z + (t : ℂ) * w = 0 := by
      rw [← qsmul_eq, ← qsmul_eq]
      exact hst
    have ht : t ≠ 0 := by
      intro ht0
      apply hne
      refine ⟨?_, ht0⟩
      rw [ht0, Rat.cast_zero, zero_mul, add_zero] at hst'
      rcases mul_eq_zero.mp hst' with h | h
      · exact_mod_cast h
      · exact absurd h hz0
    obtain ⟨q, hq⟩ : ∃ q : ℚ, w = (q : ℂ) * z := by
      refine ⟨-s / t, ?_⟩
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      push_cast
      field_simp
      linear_combination hst'
    have hq1 : q ≠ 1 := by
      rintro rfl
      apply hzw
      rw [hq, Rat.cast_one, one_mul]
    exact htz (alg_of_rel z w q hz hw hz0 hq hq1)
  obtain ⟨f, hf, hind⟩ := H 2 ![z, w] hli
  have hsub : schanuelGens ![z, w] ⊆ ({z, w} : Set ℂ) := by
    intro x hx
    rcases (Set.mem_union _ _ _).mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · fin_cases i <;> simp
    · fin_cases i <;> simp [hz, hw]
  have hle : IntermediateField.adjoin ℚ (schanuelGens ![z, w]) ≤
      IntermediateField.adjoin ℚ ({z, w} : Set ℂ) :=
    IntermediateField.adjoin_le_iff.mpr (hsub.trans (IntermediateField.subset_adjoin ℚ _))
  let g : Fin 2 → IntermediateField.adjoin ℚ ({z, w} : Set ℂ) := fun i => ⟨f i, hle (hf i)⟩
  have hg : AlgebraicIndependent ℚ g :=
    AlgebraicIndependent.of_comp (IntermediateField.val _) hind
  have h2 : Cardinal.mk (Fin 2) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({z, w} : Set ℂ)) :=
    hg.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at h2
  exact_mod_cast h2
