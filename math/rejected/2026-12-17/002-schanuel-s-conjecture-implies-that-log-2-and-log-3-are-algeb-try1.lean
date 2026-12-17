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
def Result : Prop := AlgebraicIndependent ℚ ![Real.log 2, Real.log 3]

-- @@ Proof
theorem nat_sum_case (a b : ℕ) (h : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0) :
    a = 0 ∧ b = 0 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have p1 : 0 ≤ (a : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg a) h2.le
  have p2 : 0 ≤ (b : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg b) h3.le
  have e1 : (a : ℝ) * Real.log 2 = 0 := by linarith
  have e2 : (b : ℝ) * Real.log 3 = 0 := by linarith
  rcases mul_eq_zero.mp e1 with k1 | k1
  · rcases mul_eq_zero.mp e2 with k2 | k2
    · exact ⟨by exact_mod_cast k1, by exact_mod_cast k2⟩
    · linarith
  · linarith

theorem nat_eq_case (a b : ℕ) (h : (a : ℝ) * Real.log 2 = (b : ℝ) * Real.log 3) :
    a = 0 ∧ b = 0 := by
  have hlog : Real.log ((2 : ℝ) ^ a) = Real.log ((3 : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow]; exact h
  have hpow : (2 : ℝ) ^ a = (3 : ℝ) ^ b :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog
  have hnat : (2 : ℕ) ^ a = 3 ^ b := by exact_mod_cast hpow
  have hodd : Odd (3 ^ b : ℕ) := Odd.pow ⟨1, by norm_num⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [pow_zero] at hnat
    refine ⟨rfl, ?_⟩
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact hb
    · exfalso
      have h3 : 3 ≤ 3 ^ b := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      generalize 3 ^ b = N at hnat h3
      omega
  · exfalso
    have heven : Even (2 ^ a : ℕ) := (Nat.even_pow).mpr ⟨even_two, ha.ne'⟩
    rw [hnat] at heven
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := heven
    generalize 3 ^ b = N at hk hm
    omega

theorem int_log_indep (A B : ℤ) (h : (A : ℝ) * Real.log 2 + (B : ℝ) * Real.log 3 = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg A <;>
    obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg B
  · push_cast at h
    obtain ⟨rfl, rfl⟩ := nat_sum_case a b h
    simp
  · push_cast at h
    obtain ⟨rfl, rfl⟩ := nat_eq_case a b (by linarith)
    simp
  · push_cast at h
    obtain ⟨rfl, rfl⟩ := nat_eq_case a b (by linarith)
    simp
  · push_cast at h
    obtain ⟨rfl, rfl⟩ := nat_sum_case a b (by linarith)
    simp

theorem rat_log_indep (s t : ℚ) (h : (s : ℝ) * Real.log 2 + (t : ℝ) * Real.log 3 = 0) :
    s = 0 ∧ t = 0 := by
  have hs' : (s : ℝ) * (s.den : ℝ) = (s.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num s
  have ht' : (t : ℝ) * (t.den : ℝ) = (t.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num t
  have hint : ((s.num * t.den : ℤ) : ℝ) * Real.log 2 +
      ((t.num * s.den : ℤ) : ℝ) * Real.log 3 = 0 := by
    push_cast
    linear_combination ((s.den : ℝ) * (t.den : ℝ)) * h - ((t.den : ℝ) * Real.log 2) * hs'
      - ((s.den : ℝ) * Real.log 3) * ht'
  obtain ⟨hA, hB⟩ := int_log_indep _ _ hint
  have htd : (t.den : ℤ) ≠ 0 := by have := t.den_pos; omega
  have hsd : (s.den : ℤ) ≠ 0 := by have := s.den_pos; omega
  refine ⟨?_, ?_⟩
  · have : s.num = 0 := by
      rcases mul_eq_zero.mp hA with h0 | h0
      · exact h0
      · exact absurd h0 htd
    exact Rat.num_eq_zero.mp this
  · have : t.num = 0 := by
      rcases mul_eq_zero.mp hB with h0 | h0
      · exact h0
      · exact absurd h0 hsd
    exact Rat.num_eq_zero.mp this

theorem log23_linInd :
    LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hreal : (s : ℝ) * Real.log 2 + (t : ℝ) * Real.log 3 = 0 := by
    rw [Rat.smul_def, Rat.smul_def] at hst
    have hc : (((s : ℝ) * Real.log 2 + (t : ℝ) * Real.log 3 : ℝ) : ℂ) = 0 := by
      push_cast; exact hst
    exact_mod_cast hc
  exact rat_log_indep s t hreal

theorem two_le_of_subset_singleton {α : Type*} {u : Set α} {c : α}
    (h2 : (2 : Cardinal) ≤ Cardinal.mk u) (hu : u ⊆ {c}) : False := by
  have h1 : Cardinal.mk u ≤ 1 :=
    (Cardinal.mk_le_mk_of_subset hu).trans_eq (Cardinal.mk_singleton c)
  have h21 := h2.trans h1
  first
  | exact absurd h21 (not_le.mpr Cardinal.one_lt_two)
  | exact absurd h21 (not_le.mpr one_lt_two)
  | norm_num at h21
  | simp at h21

theorem isAlgebraic_of_div {K : Type*} [Field K] [Algebra ℚ K] (R0 : Subalgebra ℚ K)
    (e r s : K) (hr : r ∈ R0) (hs : s ∈ R0) (hs0 : s ≠ 0) (he : e = r / s) :
    IsAlgebraic R0 e := by
  refine ⟨Polynomial.C (⟨s, hs⟩ : R0) * Polynomial.X - Polynomial.C (⟨r, hr⟩ : R0), ?_, ?_⟩
  · intro h
    apply hs0
    have h0 := congrArg (Polynomial.aeval (0 : K)) h
    have h1 := congrArg (Polynomial.aeval (1 : K)) h
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
      map_zero] at h0 h1
    have h0' : s * 0 - r = 0 := h0
    have h1' : s * 1 - r = 0 := h1
    linear_combination h1' - h0'
  · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
    show s * e - r = 0
    rw [he]
    first
    | (rw [mul_div_cancel₀ r hs0, sub_self])
    | (field_simp; done)
    | (field_simp; ring)
    | (rw [mul_comm, div_mul_cancel₀ r hs0, sub_self])

theorem key_lemma (x y : ℂ) (L : IntermediateField ℚ ℂ)
    (hL : L = IntermediateField.adjoin ℚ ({x, y} : Set ℂ))
    (f : Fin 2 → ℂ) (hf : ∀ i, f i ∈ L) (hind : AlgebraicIndependent ℚ f) :
    AlgebraicIndependent ℚ ![x, y] := by
  have hx : x ∈ L := by
    rw [hL]; exact IntermediateField.subset_adjoin ℚ ({x, y} : Set ℂ) (by simp)
  have hy : y ∈ L := by
    rw [hL]; exact IntermediateField.subset_adjoin ℚ ({x, y} : Set ℂ) (by simp)
  have himg : (L.val '' ({⟨x, hx⟩, ⟨y, hy⟩} : Set L)) = ({x, y} : Set ℂ) := by
    first
    | (rw [Set.image_insert_eq, Set.image_singleton]; rfl)
    | simp
    | (ext w; simp)
  have hlift : ∀ c ∈ Algebra.adjoin ℚ ({x, y} : Set ℂ),
      ∃ c' ∈ Algebra.adjoin ℚ ({⟨x, hx⟩, ⟨y, hy⟩} : Set L), (c' : ℂ) = c := by
    intro c hc
    have hc' : c ∈ (Algebra.adjoin ℚ ({⟨x, hx⟩, ⟨y, hy⟩} : Set L)).map L.val := by
      first
      | (rw [AlgHom.map_adjoin, himg]; exact hc)
      | (rw [← Algebra.adjoin_image, himg]; exact hc)
    obtain ⟨c', hc'', hcc⟩ := Subalgebra.mem_map.mp hc'
    exact ⟨c', hc'', hcc⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ ({⟨x, hx⟩, ⟨y, hy⟩} : Set L)) L := by
    refine ⟨fun e => ?_⟩
    have he2 : (e : ℂ) ∈ IntermediateField.adjoin ℚ ({x, y} : Set ℂ) := by
      rw [← hL]; exact e.2
    obtain ⟨r, hr, s, hs, hrs⟩ : ∃ r ∈ Algebra.adjoin ℚ ({x, y} : Set ℂ),
        ∃ s ∈ Algebra.adjoin ℚ ({x, y} : Set ℂ), (e : ℂ) = r / s := by
      first
      | exact IntermediateField.mem_adjoin_iff_div.mp he2
      | (obtain ⟨r, hr, s, hs, h⟩ := (Subfield.mem_closure_iff
            (s := Set.range (algebraMap ℚ ℂ) ∪ ({x, y} : Set ℂ))).mp he2
         refine ⟨r, ?_, s, ?_, h.symm⟩
         · rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure]; exact hr
         · rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure]; exact hs)
    obtain ⟨r', hr', rfl⟩ := hlift r hr
    obtain ⟨s', hs', rfl⟩ := hlift s hs
    by_cases hs0 : s' = 0
    · have : e = 0 := by
        apply Subtype.ext
        rw [hrs, hs0]; simp
      rw [this]; exact isAlgebraic_zero
    · refine isAlgebraic_of_div _ e r' s' hr' hs' hs0 (Subtype.ext ?_)
      rw [hrs]
      first
      | rfl
      | simp
      | exact (IntermediateField.coe_div _ _ _).symm
  have hind' : AlgebraicIndependent ℚ (fun i => (⟨f i, hf i⟩ : L)) := by
    have hfg : (L.val ∘ fun i => (⟨f i, hf i⟩ : L)) = f := by funext i; rfl
    exact AlgebraicIndependent.of_comp L.val (by rw [hfg]; exact hind)
  obtain ⟨u, hut, hu⟩ : ∃ u : Set L, u ⊆ ({⟨x, hx⟩, ⟨y, hy⟩} : Set L) ∧
      IsTranscendenceBasis ℚ ((↑) : u → L) := by
    first
    | exact exists_isTranscendenceBasis_subset _
    | exact exists_isTranscendenceBasis_subset
    | exact exists_isTranscendenceBasis_subset (R := ℚ) _
    | (obtain ⟨u, -, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (∅ : Set L)
          ({⟨x, hx⟩, ⟨y, hy⟩} : Set L) (Set.empty_subset _)
          (by first
              | exact algebraicIndependent_empty_type
              | exact algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ L).injective
              | exact (algebraicIndependent_empty_iff ℚ L).mpr (algebraMap ℚ L).injective)
       exact ⟨u, hut, hu⟩)
  have hcard : (2 : Cardinal) ≤ Cardinal.mk u := by
    have h1 := hind'.cardinalMk_le_trdeg
    first
    | (simp only [Cardinal.mk_fin, Nat.cast_ofNat] at h1
       exact h1.trans_eq hu.cardinalMk_eq_trdeg.symm)
    | (simp only [Cardinal.mk_fin, Nat.cast_ofNat] at h1
       exact h1.trans_eq (IsTranscendenceBasis.cardinalMk_eq_trdeg hu).symm)
    | (simp only [Cardinal.mk_fin, Nat.cast_ofNat] at h1
       have h3 := hu.lift_cardinalMk_eq_trdeg
       simp only [Cardinal.lift_id, Cardinal.lift_uzero] at h3
       exact h1.trans_eq h3.symm)
  have hxu : (⟨x, hx⟩ : L) ∈ u := by
    by_contra hn
    refine two_le_of_subset_singleton (c := (⟨y, hy⟩ : L)) hcard ?_
    intro w hw
    rcases hut hw with rfl | h
    · exact absurd hw hn
    · exact h
  have hyu : (⟨y, hy⟩ : L) ∈ u := by
    by_contra hn
    refine two_le_of_subset_singleton (c := (⟨x, hx⟩ : L)) hcard ?_
    intro w hw
    rcases hut hw with h | h
    · exact h
    · have h' : w = ⟨y, hy⟩ := h
      subst h'
      exact absurd hw hn
  have hxy : x ≠ y := by
    intro hxy
    refine two_le_of_subset_singleton (c := (⟨x, hx⟩ : L)) hcard ?_
    intro w hw
    rcases hut hw with h | h
    · exact h
    · show w = ⟨x, hx⟩
      have h' : w = ⟨y, hy⟩ := h
      rw [h']
      exact Subtype.ext hxy.symm
  have hS : AlgebraicIndependent ℚ ((↑) : u → L) := by
    first
    | exact hu.1
    | exact hu.algebraicIndependent
  have hinj : Function.Injective (![⟨⟨x, hx⟩, hxu⟩, ⟨⟨y, hy⟩, hyu⟩] : Fin 2 → u) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | exact absurd (congrArg (fun w : u => ((w : L) : ℂ)) hij) hxy
      | exact absurd (congrArg (fun w : u => ((w : L) : ℂ)) hij).symm hxy
      | exact (hxy (by simpa using congrArg (fun w : u => ((w : L) : ℂ)) hij)).elim
      | exact (hxy (by simpa using (congrArg (fun w : u => ((w : L) : ℂ)) hij).symm)).elim
  have hfin := (hS.comp _ hinj).map' (f := L.val) (fun a b h => Subtype.ext h)
  convert hfin using 1
  funext i
  fin_cases i <;> rfl

theorem two_mem (K : IntermediateField ℚ ℂ) : (2 : ℂ) ∈ K := by
  first
  | simpa using K.algebraMap_mem (2 : ℚ)
  | simpa using natCast_mem K 2

theorem three_mem (K : IntermediateField ℚ ℂ) : (3 : ℂ) ∈ K := by
  first
  | simpa using K.algebraMap_mem (3 : ℚ)
  | simpa using natCast_mem K 3

theorem complex_version (H : Hypothesis) :
    AlgebraicIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
  obtain ⟨f, hf, hind⟩ := H 2 ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] log23_linInd
  have e2 : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)] <;> norm_num
  have e3 : Complex.exp ((Real.log 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)] <;> norm_num
  have hle : IntermediateField.adjoin ℚ (schanuelGens ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]) ≤
      IntermediateField.adjoin ℚ ({(Real.log 2 : ℂ), (Real.log 3 : ℂ)} : Set ℂ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hw
    rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · fin_cases j
      · show ((Real.log 2 : ℝ) : ℂ) ∈ _
        exact IntermediateField.subset_adjoin ℚ
          ({(Real.log 2 : ℂ), (Real.log 3 : ℂ)} : Set ℂ) (by simp)
      · show ((Real.log 3 : ℝ) : ℂ) ∈ _
        exact IntermediateField.subset_adjoin ℚ
          ({(Real.log 2 : ℂ), (Real.log 3 : ℂ)} : Set ℂ) (by simp)
    · fin_cases j
      · show Complex.exp ((Real.log 2 : ℝ) : ℂ) ∈ _
        rw [e2]; exact two_mem _
      · show Complex.exp ((Real.log 3 : ℝ) : ℂ) ∈ _
        rw [e3]; exact three_mem _
  exact key_lemma _ _ _ rfl f (fun i => hle (hf i)) hind

theorem main : Hypothesis → Result := by
  intro H
  have hC := complex_version H
  unfold Result
  have hcomp : ((Complex.ofRealAm.restrictScalars ℚ : ℝ →ₐ[ℚ] ℂ) ∘ ![Real.log 2, Real.log 3]) =
      ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
    funext i
    fin_cases i
    all_goals first | rfl | simp
  rw [← hcomp] at hC
  exact AlgebraicIndependent.of_comp _ hC
