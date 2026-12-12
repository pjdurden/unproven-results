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
/-- `e` and `e^e` are algebraically independent over `ℚ`. -/
def Result : Prop :=
  AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Complex.exp 1)]

-- @@ Proof
lemma not_algIndep_of_isAlgebraic {ι : Type} (x : ι → ℂ) (i : ι)
    (hi : IsAlgebraic ℚ (x i)) : ¬ AlgebraicIndependent ℚ x := by
  intro h
  first
  | exact absurd hi (h.transcendental i)
  | exact absurd hi (algebraicIndependent_unique_type_iff.mp
      (h.comp (fun _ : Unit => i) (fun _ _ _ => rfl)))

lemma exp_one_ne_rat (H : Hypothesis) (q : ℚ) : Complex.exp 1 ≠ (q : ℂ) := by
  intro hq
  have hlin : LinearIndependent ℚ (fun _ : Fin 1 => (1 : ℂ)) := by
    first
    | exact linearIndependent_unique _ one_ne_zero
    | exact (linearIndependent_unique_iff _).mpr one_ne_zero
    | exact linearIndependent_unique_iff.mpr one_ne_zero
    | (rw [linearIndependent_unique_iff]; exact one_ne_zero)
  obtain ⟨f, hf, hind⟩ := H 1 (fun _ => 1) hlin
  have hsub : IntermediateField.adjoin ℚ (schanuelGens (fun _ : Fin 1 => (1 : ℂ)))
      ≤ (⊥ : IntermediateField ℚ ℂ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    unfold schanuelGens at hw
    rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact IntermediateField.mem_bot.mpr ⟨1, by simp⟩
    · refine IntermediateField.mem_bot.mpr ⟨q, ?_⟩
      first
      | simp [hq]
      | (simp; rw [hq]; rfl)
      | (rw [hq]; rfl)
  have h0 : f 0 ∈ (⊥ : IntermediateField ℚ ℂ) := hsub (hf 0)
  rw [IntermediateField.mem_bot] at h0
  obtain ⟨c, hc⟩ := h0
  have halg : IsAlgebraic ℚ (f 0) := by
    rw [← hc]
    exact isAlgebraic_algebraMap c
  exact not_algIndep_of_isAlgebraic f 0 halg hind

lemma linIndep_one_e (H : Hypothesis) :
    LinearIndependent ℚ ![(1 : ℂ), Complex.exp 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    refine ⟨?_, rfl⟩
    simpa using hst
  · exfalso
    have hst' : (s : ℂ) + (t : ℂ) * Complex.exp 1 = 0 := by
      first
      | simpa [Algebra.smul_def] using hst
      | simpa [Rat.smul_def] using hst
      | (rw [Rat.smul_def, Rat.smul_def, mul_one] at hst; exact hst)
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    apply exp_one_ne_rat H (-s / t)
    push_cast
    rw [eq_div_iff ht']
    linear_combination hst'

lemma isAlgebraic_of_mul_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (w : A) (b c : R) (hb : b ≠ 0) (h : algebraMap R A b * w = algebraMap R A c) :
    IsAlgebraic R w := by
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C c, ?_, ?_⟩
  · intro hp
    apply hb
    first
    | (have h1 := congrArg Polynomial.derivative hp
       simpa using h1)
    | (have h1 := congrArg (fun p => p.coeff 1) hp
       simpa using h1)
    | (have h1 := congrArg (fun p => Polynomial.eval 0 (Polynomial.derivative p)) hp
       simpa using h1)
  · simp [h]

lemma card_le_one_of_subset_singleton {α : Type} (u : Set α) (a : α) (h : u ⊆ {a}) :
    Cardinal.mk u ≤ 1 :=
  (Cardinal.mk_le_mk_of_subset h).trans (Cardinal.mk_singleton a).le

lemma fin_two_not_le_one : ¬ (Cardinal.mk (Fin 2) ≤ 1) := by
  intro h
  rw [Cardinal.mk_fin] at h
  first
  | (rw [← Nat.cast_one, Cardinal.natCast_le] at h; omega)
  | exact absurd h (by norm_num)

lemma indep_pair_of_gen {K : Type} [Field K] [Algebra ℚ K] (x y : K)
    (hdiv : ∀ w : K, ∃ r ∈ Algebra.adjoin ℚ ({x, y} : Set K),
      ∃ s ∈ Algebra.adjoin ℚ ({x, y} : Set K), w = r / s)
    (f : Fin 2 → K) (hf : AlgebraicIndependent ℚ f) :
    AlgebraicIndependent ℚ ![x, y] := by
  have halg : ∀ w : K, IsAlgebraic (Algebra.adjoin ℚ ({x, y} : Set K)) w := by
    intro w
    obtain ⟨r, hr, s, hs, hw⟩ := hdiv w
    by_cases hs0 : s = 0
    · have hw0 : w = 0 := by rw [hw, hs0, div_zero]
      rw [hw0]
      refine isAlgebraic_of_mul_eq 0 1 0 ?_ ?_
      · intro h
        exact (one_ne_zero : (1 : K) ≠ 0) (congrArg Subtype.val h)
      · simp
    · refine isAlgebraic_of_mul_eq w ⟨s, hs⟩ ⟨r, hr⟩ ?_ ?_
      · intro h
        exact hs0 (congrArg Subtype.val h)
      · have key : s * w = r := by
          rw [hw, mul_div_assoc', mul_comm, mul_div_assoc, div_self hs0, mul_one]
        first
        | exact key
        | (simp only [Subalgebra.algebraMap_eq, Subalgebra.coe_val]; exact key)
        | simpa using key
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ ({x, y} : Set K)) K := ⟨halg⟩
  have hemp : AlgebraicIndependent ℚ ((↑) : (∅ : Set K) → K) := by
    first
    | exact algebraicIndependent_empty
    | exact algebraicIndependent_empty_type
    | exact hf.to_subtype_range.mono (Set.empty_subset _)
    | exact algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ K).injective
  obtain ⟨u, -, hut, hu⟩ : ∃ u : Set K, (∅ : Set K) ⊆ u ∧ u ⊆ ({x, y} : Set K) ∧
      IsTranscendenceBasis ℚ ((↑) : u → K) := by
    first
    | exact exists_isTranscendenceBasis_between (R := ℚ) ∅ ({x, y} : Set K)
        (Set.empty_subset _) hemp
    | exact exists_isTranscendenceBasis_between (R := ℚ) ∅ ({x, y} : Set K)
        (Set.empty_subset _) hemp inferInstance
    | exact exists_isTranscendenceBasis_between ∅ ({x, y} : Set K)
        (Set.empty_subset _) hemp
  have h2 : Cardinal.lift.{0} (Cardinal.mk (Fin 2)) ≤
      Cardinal.lift.{0} (Algebra.trdeg ℚ K) := by
    first
    | exact hf.lift_cardinalMk_le_trdeg
    | exact AlgebraicIndependent.lift_cardinalMk_le_trdeg hf
  have hu2 : Cardinal.lift.{0} (Cardinal.mk u) =
      Cardinal.lift.{0} (Algebra.trdeg ℚ K) := by
    first
    | exact hu.lift_cardinalMk_eq_trdeg
    | exact IsTranscendenceBasis.lift_cardinalMk_eq_trdeg hu
    | exact lift_cardinalMk_eq_trdeg hu
  have hle : Cardinal.mk (Fin 2) ≤ Cardinal.mk u :=
    Cardinal.lift_le.mp (h2.trans hu2.symm.le)
  have hxu : x ∈ u := by
    by_contra hn
    apply fin_two_not_le_one
    refine hle.trans (card_le_one_of_subset_singleton u y ?_)
    intro v hv
    rcases hut hv with h | h
    · subst h
      exact absurd hv hn
    · exact h
  have hyu : y ∈ u := by
    by_contra hn
    apply fin_two_not_le_one
    refine hle.trans (card_le_one_of_subset_singleton u x ?_)
    intro v hv
    rcases hut hv with h | h
    · exact h
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact absurd hv hn
  have hne : x ≠ y := by
    intro heq
    apply fin_two_not_le_one
    refine hle.trans (card_le_one_of_subset_singleton u x ?_)
    intro v hv
    rcases hut hv with h | h
    · exact h
    · rw [Set.mem_singleton_iff] at h ⊢
      rw [h, heq]
  have hui : AlgebraicIndependent ℚ (Subtype.val : u → K) := by
    first
    | exact hu.1
    | exact hu.algebraicIndependent
  have hg : Function.Injective (![⟨x, hxu⟩, ⟨y, hyu⟩] : Fin 2 → u) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd (congrArg Subtype.val hij) hne
      | exact absurd (congrArg Subtype.val hij).symm hne
  have hfin := hui.comp _ hg
  have heq : (Subtype.val : u → K) ∘ (![⟨x, hxu⟩, ⟨y, hyu⟩] : Fin 2 → u) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  first
  | (rw [heq] at hfin; exact hfin)
  | exact heq ▸ hfin
  | (convert hfin using 1 <;> first | exact heq.symm | exact heq)

lemma hdiv_adjoin (G : Set ℂ) (x y : ℂ) (hG : G ⊆ Algebra.adjoin ℚ ({x, y} : Set ℂ))
    (hx : x ∈ IntermediateField.adjoin ℚ G) (hy : y ∈ IntermediateField.adjoin ℚ G)
    (w : IntermediateField.adjoin ℚ G) :
    ∃ r ∈ Algebra.adjoin ℚ
        ({⟨x, hx⟩, ⟨y, hy⟩} : Set (IntermediateField.adjoin ℚ G)),
      ∃ s ∈ Algebra.adjoin ℚ
        ({⟨x, hx⟩, ⟨y, hy⟩} : Set (IntermediateField.adjoin ℚ G)),
        w = r / s := by
  have hmem : ∃ r ∈ Algebra.adjoin ℚ G, ∃ s ∈ Algebra.adjoin ℚ G, (w : ℂ) = r / s := by
    first
    | exact IntermediateField.mem_adjoin_iff_div.mp w.2
    | exact (IntermediateField.mem_adjoin_iff_div _).mp w.2
    | (have h2 := w.2
       rw [IntermediateField.mem_adjoin_iff] at h2
       obtain ⟨p, q, hpq⟩ := h2
       have hR : Algebra.adjoin ℚ G = (MvPolynomial.aeval (Subtype.val : G → ℂ)).range := by
         rw [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe]
       refine ⟨_, ?_, _, ?_, hpq⟩
       · rw [hR]; exact AlgHom.mem_range.mpr ⟨p, rfl⟩
       · rw [hR]; exact AlgHom.mem_range.mpr ⟨q, rfl⟩)
  obtain ⟨r, hr, s, hs, hw⟩ := hmem
  have himg : (IntermediateField.adjoin ℚ G).val ''
      ({⟨x, hx⟩, ⟨y, hy⟩} : Set (IntermediateField.adjoin ℚ G)) = {x, y} := by
    rw [Set.image_pair]
    all_goals first | rfl | simp
  have hmap : (Algebra.adjoin ℚ
      ({⟨x, hx⟩, ⟨y, hy⟩} : Set (IntermediateField.adjoin ℚ G))).map
      (IntermediateField.adjoin ℚ G).val = Algebra.adjoin ℚ ({x, y} : Set ℂ) := by
    rw [← himg]
    first
    | exact (Algebra.adjoin_image ℚ _ _).symm
    | exact AlgHom.map_adjoin _ _
  have hr' : r ∈ (Algebra.adjoin ℚ
      ({⟨x, hx⟩, ⟨y, hy⟩} : Set (IntermediateField.adjoin ℚ G))).map
      (IntermediateField.adjoin ℚ G).val := by
    rw [hmap]; exact Algebra.adjoin_le hG hr
  have hs' : s ∈ (Algebra.adjoin ℚ
      ({⟨x, hx⟩, ⟨y, hy⟩} : Set (IntermediateField.adjoin ℚ G))).map
      (IntermediateField.adjoin ℚ G).val := by
    rw [hmap]; exact Algebra.adjoin_le hG hs
  obtain ⟨r', hr'm, hr'v⟩ := Subalgebra.mem_map.mp hr'
  obtain ⟨s', hs'm, hs'v⟩ := Subalgebra.mem_map.mp hs'
  refine ⟨r', hr'm, s', hs'm, ?_⟩
  apply Subtype.ext
  rw [hw, ← hr'v, ← hs'v]
  all_goals first | rfl | simp

lemma indep_of_field (G : Set ℂ) (x y : ℂ) (hG : G ⊆ Algebra.adjoin ℚ ({x, y} : Set ℂ))
    (hx : x ∈ IntermediateField.adjoin ℚ G) (hy : y ∈ IntermediateField.adjoin ℚ G)
    (f : Fin 2 → ℂ) (hf : ∀ i, f i ∈ IntermediateField.adjoin ℚ G)
    (hind : AlgebraicIndependent ℚ f) : AlgebraicIndependent ℚ ![x, y] := by
  have hf' : AlgebraicIndependent ℚ
      (fun i => (⟨f i, hf i⟩ : IntermediateField.adjoin ℚ G)) := by
    first
    | exact AlgebraicIndependent.of_comp (IntermediateField.adjoin ℚ G).val hind
    | exact hind.of_comp (IntermediateField.adjoin ℚ G).val
  have hK := indep_pair_of_gen (K := IntermediateField.adjoin ℚ G) ⟨x, hx⟩ ⟨y, hy⟩
    (hdiv_adjoin G x y hG hx hy) _ hf'
  have hinj : Function.Injective (IntermediateField.adjoin ℚ G).val := by
    first
    | exact Subtype.val_injective
    | exact RingHom.injective _
    | exact (IntermediateField.adjoin ℚ G).val.injective
  have hmap : AlgebraicIndependent ℚ ((IntermediateField.adjoin ℚ G).val ∘
      ![(⟨x, hx⟩ : IntermediateField.adjoin ℚ G), ⟨y, hy⟩]) := by
    first
    | exact hK.map' hinj
    | exact AlgebraicIndependent.map' hK hinj
  have heq : ((IntermediateField.adjoin ℚ G).val ∘
      ![(⟨x, hx⟩ : IntermediateField.adjoin ℚ G), ⟨y, hy⟩] : Fin 2 → ℂ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  first
  | (rw [heq] at hmap; exact hmap)
  | exact heq ▸ hmap
  | (convert hmap using 1 <;> first | exact heq.symm | exact heq)

theorem main : Hypothesis → Result := by
  intro H
  show AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Complex.exp 1)]
  obtain ⟨f, hf, hind⟩ := H 2 ![(1 : ℂ), Complex.exp 1] (linIndep_one_e H)
  have hGsub : schanuelGens ![(1 : ℂ), Complex.exp 1] ⊆
      Algebra.adjoin ℚ ({Complex.exp 1, Complex.exp (Complex.exp 1)} : Set ℂ) := by
    intro w hw
    unfold schanuelGens at hw
    rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
    all_goals first
      | exact Subalgebra.one_mem _
      | exact Algebra.subset_adjoin (Set.mem_insert _ _)
      | exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
      | (simp; done)
      | (simp; exact Algebra.subset_adjoin (by simp))
  have hx : Complex.exp 1 ∈
      IntermediateField.adjoin ℚ (schanuelGens ![(1 : ℂ), Complex.exp 1]) := by
    apply IntermediateField.subset_adjoin
    unfold schanuelGens
    exact Or.inr ⟨0, by simp⟩
  have hy : Complex.exp (Complex.exp 1) ∈
      IntermediateField.adjoin ℚ (schanuelGens ![(1 : ℂ), Complex.exp 1]) := by
    apply IntermediateField.subset_adjoin
    unfold schanuelGens
    exact Or.inr ⟨1, by simp⟩
  exact indep_of_field (schanuelGens ![(1 : ℂ), Complex.exp 1]) (Complex.exp 1)
    (Complex.exp (Complex.exp 1)) hGsub hx hy f hf hind
