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
/-- The numbers `e` and `e^e` are algebraically independent over `ℚ`
(in particular `e^e` is transcendental). -/
def Result : Prop :=
  AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Complex.exp 1)]

-- @@ Proof
lemma alg_of_mem_adjoin {S : Set ℂ} (hS : ∀ x ∈ S, IsAlgebraic ℚ x) {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic ℚ x := by
  have hint : ∀ y ∈ S, IsIntegral ℚ y := by
    intro y hy
    first
    | exact (hS y hy).isIntegral
    | exact isAlgebraic_iff_isIntegral.mp (hS y hy)
  haveI hA : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ S) := by
    first
    | exact IntermediateField.isAlgebraic_adjoin hint
    | exact IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic.mpr hS
  have h1 : IsAlgebraic ℚ (⟨x, hx⟩ : IntermediateField.adjoin ℚ S) :=
    Algebra.IsAlgebraic.isAlgebraic _
  have h1' : IsIntegral ℚ (⟨x, hx⟩ : IntermediateField.adjoin ℚ S) := by
    first
    | exact h1.isIntegral
    | exact isAlgebraic_iff_isIntegral.mp h1
  have h2 := h1'.map (IntermediateField.adjoin ℚ S).val
  exact h2.isAlgebraic

lemma exp_one_transc (H : Hypothesis) : Transcendental ℚ (Complex.exp 1) := by
  unfold Hypothesis at H
  intro halg
  have hli : LinearIndependent ℚ ![(1 : ℂ)] := by
    first
    | (rw [linearIndependent_unique_iff]; simp)
    | exact linearIndependent_unique _ (by simp)
  obtain ⟨f, hfm, hfi⟩ := H 1 ![(1 : ℂ)] hli
  have hT : Transcendental ℚ (f 0) := hfi.transcendental 0
  apply hT
  refine alg_of_mem_adjoin ?_ (hfm 0)
  intro x hx
  rw [schanuelGens, Set.mem_union] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
  · first
    | exact (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
    | simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  · first
    | exact halg
    | simpa using halg

lemma li_one_e (H : Hypothesis) : LinearIndependent ℚ ![(1 : ℂ), Complex.exp 1] := by
  have ht := exp_one_transc H
  rw [LinearIndependent.pair_iff]
  intro s t h
  first
  | simp only [Rat.smul_def] at h
  | simp only [Algebra.smul_def, eq_ratCast] at h
  by_cases htz : t = 0
  · subst htz
    refine ⟨?_, rfl⟩
    simpa using h
  · exfalso
    apply ht
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast htz
    have heq : Complex.exp 1 = ((-s / t : ℚ) : ℂ) := by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff htc]
      linear_combination h
    rw [heq]
    have hq := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-s / t)
    first
    | (rwa [eq_ratCast] at hq)
    | simpa using hq

lemma exp_one_ne_exp_exp_one : Complex.exp 1 ≠ Complex.exp (Complex.exp 1) := by
  intro h
  have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_one]
  rw [h1, ← Complex.ofReal_exp] at h
  have h2 : Real.exp 1 = Real.exp (Real.exp 1) := Complex.ofReal_injective h
  have h3 : Real.exp 1 + 1 ≤ Real.exp (Real.exp 1) := Real.add_one_le_exp _
  linarith

def eK : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ)

lemma exp_one_mem_eK : Complex.exp 1 ∈ eK :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)

lemma exp_exp_mem_eK : Complex.exp (Complex.exp 1) ∈ eK :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

def u0 : eK := ⟨Complex.exp 1, exp_one_mem_eK⟩

def u1 : eK := ⟨Complex.exp (Complex.exp 1), exp_exp_mem_eK⟩

def sK : Set eK :=
  (Subtype.val : eK → ℂ) ⁻¹' {Complex.exp 1, Complex.exp (Complex.exp 1)}

lemma u0_ne_u1 : u0 ≠ u1 := fun h => exp_one_ne_exp_exp_one (congrArg Subtype.val h)

lemma mem_sK {x : eK} (hx : x ∈ sK) : x = u0 ∨ x = u1 := by
  rcases hx with hx | hx
  · left; exact Subtype.ext hx
  · right; exact Subtype.ext hx

lemma eK_le_map : eK ≤ (IntermediateField.adjoin ℚ sK).map eK.val := by
  refine (IntermediateField.adjoin_le_iff.mpr ?_ :
    IntermediateField.adjoin ℚ ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ) ≤ _)
  intro y hy
  have hyK : y ∈ eK := IntermediateField.subset_adjoin ℚ _ hy
  show y ∈ (IntermediateField.adjoin ℚ sK).map eK.val
  rw [IntermediateField.mem_map]
  exact ⟨⟨y, hyK⟩,
    IntermediateField.subset_adjoin ℚ sK (show (⟨y, hyK⟩ : eK) ∈ sK from hy), rfl⟩

lemma sK_top : IntermediateField.adjoin ℚ sK = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : ℂ) ∈ (IntermediateField.adjoin ℚ sK).map eK.val := eK_le_map x.2
  rw [IntermediateField.mem_map] at hx
  obtain ⟨w, hw, hwx⟩ := hx
  have hwx' : w = x := Subtype.ext hwx
  rw [← hwx']
  exact hw

lemma alg_over_sK : Algebra.IsAlgebraic (Algebra.adjoin ℚ sK) eK := by
  have h1 : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ sK) eK := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin ℚ sK := by
      rw [sK_top]; exact IntermediateField.mem_top
    first
    | exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin ℚ sK)
    | simpa using isAlgebraic_algebraMap (A := eK) (⟨x, hx⟩ : IntermediateField.adjoin ℚ sK)
  haveI := h1
  first
  | exact IntermediateField.isAlgebraic_adjoin_iff_top.mp h1
  | exact IntermediateField.isAlgebraic_adjoin_iff_top.mpr h1
  | exact isAlgebraic_adjoin_iff_top.mp h1
  | exact isAlgebraic_adjoin_iff_top.mpr h1
  | exact Algebra.isAlgebraic_adjoin_iff_top.mp h1
  | exact Algebra.isAlgebraic_adjoin_iff_top.mpr h1
  | exact ⟨fun x => IntermediateField.isAlgebraic_adjoin_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic x)⟩
  | exact ⟨fun x => IntermediateField.isAlgebraic_adjoin_iff.mpr
        (Algebra.IsAlgebraic.isAlgebraic x)⟩
  | exact ⟨fun x => isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic x)⟩
  | exact ⟨fun x => isAlgebraic_adjoin_iff.mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩

theorem main : Hypothesis → Result := by
  intro H
  have hli := li_one_e H
  unfold Hypothesis at H
  obtain ⟨f, hfm, hfi⟩ := H 2 ![(1 : ℂ), Complex.exp 1] hli
  -- Step 3: the Schanuel field sits inside `ℚ(e, e^e)`.
  have hsub : IntermediateField.adjoin ℚ (schanuelGens ![(1 : ℂ), Complex.exp 1]) ≤ eK := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [schanuelGens, Set.mem_union] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
    · first
      | exact one_mem eK
      | simpa using one_mem eK
    · first
      | exact exp_one_mem_eK
      | simpa using exp_one_mem_eK
    · first
      | exact exp_one_mem_eK
      | simpa using exp_one_mem_eK
    · first
      | exact exp_exp_mem_eK
      | simpa using exp_exp_mem_eK
  let g : Fin 2 → eK := fun i => ⟨f i, hsub (hfm i)⟩
  have hg : AlgebraicIndependent ℚ g := by
    first
    | exact AlgebraicIndependent.of_comp (x := g) eK.val hfi
    | exact AlgebraicIndependent.of_comp eK.val hfi
  -- Steps 4 and 5: a transcendence basis inside `{e, e^e}`.
  haveI := alg_over_sK
  obtain ⟨t, hts, htb⟩ : ∃ t ⊆ sK, IsTranscendenceBasis ℚ (Subtype.val : t → eK) := by
    first
    | exact exists_isTranscendenceBasis_subset sK
    | exact exists_isTranscendenceBasis_subset (R := ℚ) sK
    | exact exists_isTranscendenceBasis_subset (R := ℚ) (s := sK)
    | exact exists_isTranscendenceBasis_subset
    | exact Algebra.exists_isTranscendenceBasis_subset sK
  have h2t : (2 : Cardinal) ≤ Cardinal.mk t := by
    have hA := hg.lift_cardinalMk_le_trdeg
    simp only [Cardinal.mk_fin, Cardinal.lift_id, Cardinal.lift_uzero,
      Cardinal.lift_natCast, Nat.cast_ofNat] at hA
    refine hA.trans ?_
    first
    | (haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ t) eK := by
          have h := htb.isAlgebraic
          first
          | (rwa [Subtype.range_coe] at h)
          | (rwa [Subtype.range_val] at h)
          | simpa using h
       first
       | exact trdeg_le_cardinalMk
       | exact Algebra.trdeg_le_cardinalMk
       | exact trdeg_le_cardinalMk (R := ℚ) (s := t)
       | exact Algebra.trdeg_le_cardinalMk (R := ℚ) (s := t))
    | (have h := htb.lift_cardinalMk_eq_trdeg
       try simp only [Cardinal.lift_id, Cardinal.lift_uzero] at h
       first
       | exact h.ge
       | exact h.le)
    | (have h := htb.cardinalMk_eq_trdeg
       first
       | exact h.ge
       | exact h.le)
  -- Step 6: both `e` and `e^e` lie in the basis.
  have hsingle : ∀ y : eK, t ⊆ {y} → False := by
    intro y hy
    have hc := (Cardinal.mk_le_mk_of_subset hy).trans_eq (Cardinal.mk_singleton y)
    have h21 : (2 : Cardinal) ≤ 1 := h2t.trans hc
    first
    | exact absurd h21 (not_le.mpr Cardinal.one_lt_two)
    | (norm_num at h21)
    | exact absurd h21 (by norm_num)
  have hu0 : u0 ∈ t := by
    by_contra hn
    apply hsingle u1
    intro x hx
    rcases mem_sK (hts hx) with rfl | rfl
    · exact absurd hx hn
    · exact Set.mem_singleton _
  have hu1 : u1 ∈ t := by
    by_contra hn
    apply hsingle u0
    intro x hx
    rcases mem_sK (hts hx) with rfl | rfl
    · exact Set.mem_singleton _
    · exact absurd hx hn
  -- Step 7: transfer the independence of the basis to `(e, e^e)` in `ℂ`.
  have hti : AlgebraicIndependent ℚ (Subtype.val : t → eK) := by
    first
    | exact htb.1
    | exact htb.algebraicIndependent
  let φ : Fin 2 → t := ![⟨u0, hu0⟩, ⟨u1, hu1⟩]
  have hφ : Function.Injective φ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val hij) u0_ne_u1
    · exact absurd (congrArg Subtype.val hij).symm u0_ne_u1
    · rfl
  have hcomp := hti.comp φ hφ
  have hfin : AlgebraicIndependent ℚ (eK.val ∘ (Subtype.val ∘ φ)) := by
    first
    | exact hcomp.map' (f := eK.val) Subtype.val_injective
    | exact hcomp.map' (f := eK.val) eK.val.toRingHom.injective
    | exact hcomp.map (f := eK.val) Subtype.val_injective.injOn
  show AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Complex.exp 1)]
  convert hfin using 1
  funext i
  fin_cases i <;> rfl
