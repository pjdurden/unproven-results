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
/-- `log 2` and `log 3` (as complex numbers) are algebraically independent over `ℚ`. -/
def Result : Prop :=
  AlgebraicIndependent ℚ ![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ)]

-- @@ Proof
def logPair : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ)]

lemma fin2_cases (i j k : Fin 2) (h : i ≠ j) : k = i ∨ k = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
  simp only [Fin.ext_iff]
  omega

lemma key_nat (m n : ℕ) (h : (m : ℝ) * Real.log 2 = (n : ℝ) * Real.log 3) :
    m = 0 ∧ n = 0 := by
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2 : (2 : ℝ) ^ m = (3 : ℝ) ^ n := by
    rw [← Real.log_pow, ← Real.log_pow] at h
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) h
  have h3 : (2 : ℕ) ^ m = 3 ^ n := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨rfl, ?_⟩
    have h4 : (n : ℝ) * Real.log 3 = 0 := by rw [← h]; simp
    have h5 : (n : ℝ) = 0 := (mul_eq_zero.mp h4).resolve_right l3.ne'
    exact_mod_cast h5
  · exfalso
    have h6 : 2 ∣ 3 ^ n := by
      rw [← h3]
      exact dvd_pow_self 2 (by omega)
    have h7 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h6
    omega

lemma log23_int (a b : ℤ) (h : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0) :
    a = 0 ∧ b = 0 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg a
  obtain ⟨n, hn⟩ := Int.eq_nat_or_neg b
  have p1 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) l2.le
  have p2 : 0 ≤ (n : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg n) l3.le
  have key : (m : ℝ) * Real.log 2 = (n : ℝ) * Real.log 3 := by
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> push_cast at h <;> linarith
  obtain ⟨rfl, rfl⟩ := key_nat m n key
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp

lemma logPair_linIndep : LinearIndependent ℚ logPair := by
  unfold logPair
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hst' : (s : ℂ) * ((Real.log 2 : ℝ) : ℂ) + (t : ℂ) * ((Real.log 3 : ℝ) : ℂ) = 0 := by
    rw [Algebra.smul_def, Algebra.smul_def] at hst
    simpa only [eq_ratCast] using hst
  have hR : (s : ℝ) * Real.log 2 + (t : ℝ) * Real.log 3 = 0 := by
    have h0 : (((s : ℝ) * Real.log 2 + (t : ℝ) * Real.log 3 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_ratCast, Complex.ofReal_ratCast, Complex.ofReal_zero]
      exact hst'
    exact Complex.ofReal_injective h0
  have e1 : (s : ℝ) * s.den = s.num := by exact_mod_cast Rat.mul_den_eq_num s
  have e2 : (t : ℝ) * t.den = t.num := by exact_mod_cast Rat.mul_den_eq_num t
  have hint : ((s.num * t.den : ℤ) : ℝ) * Real.log 2
      + ((t.num * s.den : ℤ) : ℝ) * Real.log 3 = 0 := by
    push_cast
    linear_combination ((s.den : ℝ) * t.den) * hR - ((t.den : ℝ) * Real.log 2) * e1
      - ((s.den : ℝ) * Real.log 3) * e2
  obtain ⟨h1, h2⟩ := log23_int _ _ hint
  have hsn : s.num = 0 :=
    (mul_eq_zero.mp h1).resolve_right (by have := t.den_pos; omega)
  have htn : t.num = 0 :=
    (mul_eq_zero.mp h2).resolve_right (by have := s.den_pos; omega)
  exact ⟨Rat.num_eq_zero.mp hsn, Rat.num_eq_zero.mp htn⟩

lemma core (z f : Fin 2 → ℂ)
    (hfK : ∀ i, f i ∈ IntermediateField.adjoin ℚ (Set.range z))
    (hf : AlgebraicIndependent ℚ f) : AlgebraicIndependent ℚ z := by
  generalize hK : IntermediateField.adjoin ℚ (Set.range z) = K at hfK
  let x' : Fin 2 → K := fun i => ⟨z i, by
    rw [← hK]; exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hcomp : (K.val ∘ x') = z := by
    funext i
    rfl
  have hmem : ∀ a : K, a ∈ IntermediateField.adjoin ℚ (Set.range x') := by
    intro a
    have h1 : (a : ℂ) ∈ (IntermediateField.adjoin ℚ (Set.range x')).map K.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, hcomp, hK]
      exact a.2
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ IntermediateField.adjoin ℚ (Set.range x'),
        K.val b = (a : ℂ) := by
      first
      | exact IntermediateField.mem_map.mp h1
      | exact h1
      | exact (Set.mem_image _ _ _).mp h1
    have hba' : b = a := Subtype.ext hba
    rw [← hba']
    exact hb
  have hspan : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x')) K := by
    refine ⟨fun a => ?_⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp (hmem a)
    rw [hrs]
    by_cases h0 : s = 0
    · rw [h0, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ (Set.range x')) * Polynomial.X
          - Polynomial.C (⟨r, hr⟩ : Algebra.adjoin ℚ (Set.range x')), ?_, ?_⟩
      · intro hp
        have h1 : (⟨s, hs⟩ : Algebra.adjoin ℚ (Set.range x')) = 0 := by
          first
          | (have hc := congrArg Polynomial.derivative hp
             rw [map_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
               sub_zero, map_zero] at hc
             exact Polynomial.C_eq_zero.mp hc)
          | (have hc := congrArg Polynomial.derivative hp
             simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X,
               Polynomial.derivative_C, sub_zero, map_zero, Polynomial.C_eq_zero] at hc
             exact hc)
          | (have hc := congrArg
               (fun (p : Polynomial (Algebra.adjoin ℚ (Set.range x'))) => p.coeff 1) hp
             simpa using hc)
        exact h0 (congrArg Subtype.val h1)
      · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
        show s * (r / s) - r = 0
        first
        | (rw [mul_comm, div_mul_cancel₀ r h0, sub_self])
        | (field_simp)
        | (field_simp; ring)
  obtain ⟨t, hts, hb⟩ : ∃ t ⊆ Set.range x', IsTranscendenceBasis ℚ ((↑) : t → K) := by
    first
    | exact exists_isTranscendenceBasis_subset (Set.range x')
    | exact exists_isTranscendenceBasis_subset (R := ℚ) (Set.range x')
    | exact exists_isTranscendenceBasis_subset (R := ℚ) (s := Set.range x')
    | exact exists_isTranscendenceBasis_subset hspan
    | exact exists_isTranscendenceBasis_subset (Set.range x') hspan
    | exact exists_isTranscendenceBasis_subset (R := ℚ) hspan
    | exact isAlgebraic_iff_exists_isTranscendenceBasis_subset.mp hspan
    | exact exists_isTranscendenceBasis_subset _
  let g : Fin 2 → K := fun i => ⟨f i, hfK i⟩
  have hg : AlgebraicIndependent ℚ g := by
    have h' : AlgebraicIndependent ℚ (K.val ∘ g) := hf
    first
    | exact h'.of_comp K.val
    | exact AlgebraicIndependent.of_comp K.val h'
  have h2t : (2 : Cardinal) ≤ Cardinal.mk t := by
    rw [hb.cardinalMk_eq_trdeg]
    have h := Cardinal.lift_le.mp hg.lift_cardinalMk_le_trdeg
    first
    | (rw [Cardinal.mk_fin] at h; exact_mod_cast h)
    | simpa using h
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.mp h2t
  obtain ⟨i, hi⟩ : ∃ i, x' i = (a : K) := hts a.2
  obtain ⟨j, hj⟩ : ∃ j, x' j = (b : K) := hts b.2
  have hij : i ≠ j := by
    rintro rfl
    exact hab (Subtype.ext (hi.symm.trans hj))
  have key : ∀ k : Fin 2, k = i ∨ k = j := fun k => fin2_cases i j k hij
  have hall : ∀ k : Fin 2, x' k ∈ t := by
    intro k
    rcases key k with rfl | rfl
    · rw [hi]; exact a.2
    · rw [hj]; exact b.2
  have htEq : t = Set.range x' :=
    Set.Subset.antisymm hts (by rintro _ ⟨k, rfl⟩; exact hall k)
  have hinj : Function.Injective x' := by
    intro k l hkl
    rcases key k with rfl | rfl <;> rcases key l with rfl | rfl
    · rfl
    · exact absurd (Subtype.ext (hi.symm.trans (hkl.trans hj))) hab
    · exact absurd (Subtype.ext (hj.symm.trans (hkl.trans hi))) (Ne.symm hab)
    · rfl
  subst htEq
  have hx' : AlgebraicIndependent ℚ x' := by
    have h0 := hb.1
    have h1 := h0.comp (fun k => (⟨x' k, k, rfl⟩ : Set.range x'))
      (fun k l h => hinj (congrArg Subtype.val h))
    exact h1
  have hz : AlgebraicIndependent ℚ (K.val ∘ x') := by
    first
    | exact hx'.map' Subtype.val_injective
    | exact hx'.map' (f := K.val) Subtype.val_injective
    | exact hx'.map' K.val.injective
  rw [hcomp] at hz
  exact hz

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  obtain ⟨f, hfmem, hf⟩ := hyp 2 logPair logPair_linIndep
  have h2 : (2 : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range logPair) := by
    have := (IntermediateField.adjoin ℚ (Set.range logPair)).algebraMap_mem (2 : ℚ)
    first
    | simp
    | simpa using this
  have h3 : (3 : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range logPair) := by
    have := (IntermediateField.adjoin ℚ (Set.range logPair)).algebraMap_mem (3 : ℚ)
    first
    | simp
    | simpa using this
  have e2 : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have e3 : Complex.exp ((Real.log 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hle : IntermediateField.adjoin ℚ (schanuelGens logPair)
      ≤ IntermediateField.adjoin ℚ (Set.range logPair) := by
    rw [IntermediateField.adjoin_le_iff]
    show Set.range logPair ∪ Set.range (fun i => Complex.exp (logPair i)) ⊆ _
    refine Set.union_subset (IntermediateField.subset_adjoin ℚ _) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · show Complex.exp ((Real.log 2 : ℝ) : ℂ) ∈ _
      rw [e2]
      exact h2
    · show Complex.exp ((Real.log 3 : ℝ) : ℂ) ∈ _
      rw [e3]
      exact h3
  exact core logPair f (fun i => hle (hfmem i)) hf
