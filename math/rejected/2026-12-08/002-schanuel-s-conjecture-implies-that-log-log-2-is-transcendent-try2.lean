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
/-- `log (log 2)` is transcendental over `ℚ`. -/
def Result : Prop :=
  Transcendental ℚ ((Real.log (Real.log 2) : ℝ) : ℂ)

-- @@ Proof
theorem adjoin_le_alg (T : IntermediateField ℚ ℂ) (S : Set ℂ)
    (hS : ∀ s ∈ S, IsAlgebraic T s) :
    ∀ x ∈ IntermediateField.adjoin ℚ S, IsAlgebraic T x := by
  intro x hx
  have hle : IntermediateField.adjoin ℚ S ≤
      (algebraicClosure T ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact hS s hs
  have := hle hx
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
  exact this

theorem trdeg_zero_of_alg (K A : Type) [Field K] [Field A] [Algebra K A]
    (h : Algebra.IsAlgebraic K A) : Algebra.trdeg K A = 0 := by
  first
  | (haveI := h; exact Algebra.trdeg_eq_zero)
  | exact (Algebra.trdeg_eq_zero_iff).2 h
  | (haveI := h; exact trdeg_eq_zero)
  | exact trdeg_eq_zero_iff.2 h
  | (have hi : AlgebraicIndependent K (fun _ : Empty => (0 : A)) :=
       algebraicIndependent_empty_type
     have hb : IsTranscendenceBasis K (fun _ : Empty => (0 : A)) := by
       rw [hi.isTranscendenceBasis_iff_isAlgebraic]
       haveI := h
       first
       | infer_instance
       | exact ⟨fun y => (h.isAlgebraic y).extendScalars
           (algebraMap _ A).injective⟩
     have := hb.lift_cardinalMk_eq_trdeg
     simpa using this.symm)

theorem nat_card_le {m k : ℕ} (h : (m : Cardinal) ≤ (k : Cardinal)) : m ≤ k := by
  exact_mod_cast h

def IsFrac (S : Set ℂ) (x : ℂ) : Prop :=
  ∃ a ∈ Algebra.adjoin ℚ S, ∃ b ∈ Algebra.adjoin ℚ S, b ≠ 0 ∧ b * x = a

def fracField (S : Set ℂ) : IntermediateField ℚ ℂ where
  carrier := {x | IsFrac S x}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, ha, b, hb, hb0, hbx⟩ := hx
    obtain ⟨c, hc, d, hd, hd0, hdy⟩ := hy
    show IsFrac S (x * y)
    exact ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, mul_ne_zero hb0 hd0,
      by rw [← hbx, ← hdy]; ring⟩
  one_mem' := by
    show IsFrac S 1
    exact ⟨1, one_mem _, 1, one_mem _, one_ne_zero, mul_one 1⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, ha, b, hb, hb0, hbx⟩ := hx
    obtain ⟨c, hc, d, hd, hd0, hdy⟩ := hy
    show IsFrac S (x + y)
    exact ⟨a * d + b * c, add_mem (mul_mem ha hd) (mul_mem hb hc), b * d,
      mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [← hbx, ← hdy]; ring⟩
  zero_mem' := by
    show IsFrac S 0
    exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, mul_zero 1⟩
  algebraMap_mem' := by
    intro r
    show IsFrac S (algebraMap ℚ ℂ r)
    exact ⟨algebraMap ℚ ℂ r, Subalgebra.algebraMap_mem _ r, 1, one_mem _, one_ne_zero,
      one_mul _⟩
  inv_mem' := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, hbx⟩ := hx
    show IsFrac S x⁻¹
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]
      exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, mul_zero 1⟩
    · refine ⟨b, hb, a, ha, ?_, ?_⟩
      · rw [← hbx]; exact mul_ne_zero hb0 hx0
      · rw [← hbx, mul_assoc, mul_inv_cancel₀ hx0, mul_one]

theorem adjoin_le_frac (t : ℂ) (S : Set ℂ) (ht : t ∈ S) :
    IntermediateField.adjoin ℚ ({t} : Set ℂ) ≤ fracField S := by
  rw [IntermediateField.adjoin_le_iff]
  intro s hs
  rw [Set.mem_singleton_iff] at hs
  rw [hs]
  show IsFrac S t
  exact ⟨t, Algebra.subset_adjoin ht, 1, one_mem _, one_ne_zero, one_mul t⟩

theorem trdeg_T_zero (t : ℂ) (ht : IsAlgebraic ℚ t) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℂ)) = 0 := by
  have h : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({t} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple ht.isIntegral
  exact trdeg_zero_of_alg _ _ h

theorem trdeg_T_le (t : ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℂ)) ≤ 1 := by
  by_cases ht : IsAlgebraic ℚ t
  · rw [trdeg_T_zero t ht]; exact zero_le_one
  · set T := IntermediateField.adjoin ℚ ({t} : Set ℂ) with hT
    let t' : T := ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩
    have hind : AlgebraicIndependent ℚ (fun _ : Unit => t') := by
      rw [algebraicIndependent_unique_type_iff]
      intro h
      apply ht
      simpa using h.algHom T.val
    have hb : IsTranscendenceBasis ℚ (fun _ : Unit => t') := by
      rw [hind.isTranscendenceBasis_iff_isAlgebraic]
      refine ⟨fun y => ?_⟩
      have hmem : t ∈ T.val '' Set.range (fun _ : Unit => t') :=
        ⟨t', ⟨(), rfl⟩, rfl⟩
      have hle := adjoin_le_frac t (T.val '' Set.range (fun _ : Unit => t')) hmem
      have hy : IsFrac (T.val '' Set.range (fun _ : Unit => t')) (y : ℂ) := hle y.2
      obtain ⟨a, ha, b, hb, hb0, hby⟩ := hy
      rw [Algebra.adjoin_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := Subalgebra.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := Subalgebra.mem_map.1 hb
      have hkey : b' * y = a' := by
        apply Subtype.ext
        exact hby
      have hB0 : (⟨b', hb'⟩ : Algebra.adjoin ℚ (Set.range fun _ : Unit => t')) ≠ 0 := by
        intro h0
        apply hb0
        have h1 : b' = 0 := congrArg Subtype.val h0
        rw [h1, map_zero]
      refine ⟨Polynomial.C (⟨b', hb'⟩ : Algebra.adjoin ℚ (Set.range fun _ : Unit => t'))
          * Polynomial.X
          - Polynomial.C (⟨a', ha'⟩ : Algebra.adjoin ℚ (Set.range fun _ : Unit => t')),
          ?_, ?_⟩
      · intro h
        apply hB0
        have h1 := congrArg (fun q => Polynomial.derivative q) h
        simpa using h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        show b' * y - a' = 0
        rw [hkey, sub_self]
    have := hb.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one, Cardinal.lift_id] at this
    exact this.symm.le

set_option maxHeartbeats 1000000 in
theorem card_le_trdeg (T : IntermediateField ℚ ℂ) {n : ℕ} (f : Fin n → ℂ)
    (hf : ∀ i, IsAlgebraic T (f i)) (hind : AlgebraicIndependent ℚ f) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ T := by
  let g : Fin n → algebraicClosure T ℂ :=
    fun i => ⟨f i, (mem_algebraicClosure_iff).2 (hf i)⟩
  have hg : AlgebraicIndependent ℚ g := by
    have : f = (IsScalarTower.toAlgHom ℚ (algebraicClosure T ℂ) ℂ) ∘ g := rfl
    rw [this] at hind
    exact hind.of_comp _
  have h1 := hg.lift_cardinalMk_le_trdeg
  have hEalg : Algebra.IsAlgebraic T (algebraicClosure T ℂ) := by
    infer_instance
  have h2 : Algebra.trdeg T (algebraicClosure T ℂ) = 0 := trdeg_zero_of_alg _ _ hEalg
  have hfs : @FaithfulSMul T (algebraicClosure T ℂ) Algebra.toSMul := by
    exact (faithfulSMul_iff_algebraMap_injective T (algebraicClosure T ℂ)).2
        (algebraMap T (algebraicClosure T ℂ)).injective
  have h3 := lift_trdeg_add_eq ℚ T (algebraicClosure T ℂ)
  rw [h2] at h3
  simp only [add_zero, Cardinal.lift_id] at h3
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_id] at h1
  calc (n : Cardinal) ≤ Algebra.trdeg ℚ (algebraicClosure T ℂ) := h1
    _ = Algebra.trdeg ℚ T := h3.symm

theorem smul_alg (q : ℚ) {x : ℂ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (q • x) := by
  rw [Algebra.smul_def]; exact (isAlgebraic_algebraMap q).mul hx

theorem main : Hypothesis → Result := by
  intro H hβ
  set L : ℂ := ((Real.log 2 : ℝ) : ℂ) with hLdef
  set β : ℂ := ((Real.log (Real.log 2) : ℝ) : ℂ) with hβdef
  have hlpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hβneg : Real.log (Real.log 2) < 0 := Real.log_neg hlpos hl1
  have hL0 : L ≠ 0 := by
    rw [hLdef]; exact_mod_cast hlpos.ne'
  have hβ0 : β ≠ 0 := by
    rw [hβdef]; exact_mod_cast hβneg.ne
  have heL : Complex.exp L = 2 := by
    rw [hLdef, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have heβ : Complex.exp β = L := by
    rw [hβdef, ← Complex.ofReal_exp, Real.exp_log hlpos]
  set T := IntermediateField.adjoin ℚ ({L} : Set ℂ) with hT
  have hLT : IsAlgebraic T L := by
    have := isAlgebraic_algebraMap (R := T) (A := ℂ)
      (⟨L, IntermediateField.mem_adjoin_simple_self ℚ L⟩ : T)
    exact this
  have hβT : IsAlgebraic T β := hβ.tower_top T
  have h2T : IsAlgebraic T (2 : ℂ) := by
    simpa using isAlgebraic_natCast (R := T) (A := ℂ) 2
  have hLtr : Transcendental ℚ L := by
    intro hLalg
    have hlin1 : LinearIndependent ℚ ![L] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simpa [hL0] using hg
    obtain ⟨f, hfmem, hfind⟩ := H 1 ![L] hlin1
    have hgen1 : ∀ s ∈ schanuelGens ![L], IsAlgebraic T s := by
      rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
      · exact hLT
      · simpa [heL] using h2T
    have h := card_le_trdeg T f (fun i => adjoin_le_alg T _ hgen1 _ (hfmem i)) hfind
    have h0 : Algebra.trdeg ℚ T = 0 := trdeg_T_zero L hLalg
    rw [h0] at h
    have h' := nat_card_le (m := 1) (k := 0) (by rw [Nat.cast_zero]; exact h)
    omega
  have hlin : LinearIndependent ℚ ![L, β] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hL0, rfl⟩
    · exfalso
      have ha : a ≠ 0 := by
        rintro rfl
        simp only [zero_smul, zero_add] at hab
        exact hb ((smul_eq_zero.mp hab).resolve_right hβ0)
      have h' : a • L = -(b • β) := eq_neg_of_add_eq_zero_left hab
      have hLeq : L = (-(b / a)) • β := by
        calc L = a⁻¹ • (a • L) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = (-(b / a)) • β := by
            rw [h', smul_neg, smul_smul, ← neg_smul,
              show -(a⁻¹ * b) = -(b / a) by ring]
      apply hLtr
      rw [hLeq]
      exact smul_alg _ hβ
  obtain ⟨f, hfmem, hfind⟩ := H 2 ![L, β] hlin
  have hgen : ∀ s ∈ schanuelGens ![L, β], IsAlgebraic T s := by
    rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
    · exact hLT
    · exact hβT
    · simpa [heL] using h2T
    · simpa [heβ] using hLT
  have h := card_le_trdeg T f (fun i => adjoin_le_alg T _ hgen _ (hfmem i)) hfind
  have h1 : Algebra.trdeg ℚ T ≤ 1 := trdeg_T_le L
  have h2 := le_trans h h1
  have h' := nat_card_le (m := 2) (k := 1) (by rw [Nat.cast_one]; exact h2)
  omega
