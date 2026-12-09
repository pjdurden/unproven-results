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
/-- `π + e` and `π · e`, viewed as complex numbers, are both transcendental over `ℚ`. -/
def Result : Prop :=
  Transcendental ℚ ((Real.pi : ℂ) + Complex.exp 1) ∧
    Transcendental ℚ ((Real.pi : ℂ) * Complex.exp 1)

-- @@ Proof
/-- A field generated over `ℚ` by one element `a` and a set of algebraic numbers contains
no two algebraically independent elements. -/
theorem trdeg_one_bound (a : ℂ) (T : Set ℂ) (hT : ∀ x ∈ T, IsAlgebraic ℚ x)
    (L : IntermediateField ℚ ℂ) (hL : L = IntermediateField.adjoin ℚ (insert a T))
    (f : Fin 2 → ℂ) (hf : ∀ i, f i ∈ L) : ¬ AlgebraicIndependent ℚ f := by
  intro hind
  have haL : a ∈ L := by
    rw [hL]; exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert a T)
  obtain ⟨α, hα⟩ : ∃ α : L, (α : ℂ) = a := ⟨⟨a, haL⟩, rfl⟩
  obtain ⟨g, hgf⟩ : ∃ g : Fin 2 → L, ∀ i, (g i : ℂ) = f i :=
    ⟨fun i => ⟨f i, hf i⟩, fun i => rfl⟩
  have hfg : f = fun i => L.val (g i) := funext fun i => (hgf i).symm
  subst hfg
  have hg : AlgebraicIndependent ℚ g := by
    first
    | exact AlgebraicIndependent.of_comp L.val hind
    | exact hind.of_comp L.val
    | (intro p q hpq
       apply hind
       show MvPolynomial.aeval (⇑L.val ∘ g) p = MvPolynomial.aeval (⇑L.val ∘ g) q
       rw [MvPolynomial.aeval_algHom_apply, MvPolynomial.aeval_algHom_apply, hpq])
  obtain ⟨B, hB⟩ : ∃ B : Subalgebra ℚ L, B = Algebra.adjoin ℚ {α} := ⟨_, rfl⟩
  have hαB : α ∈ B := by rw [hB]; exact Algebra.subset_adjoin (Set.mem_singleton α)
  have hinj : Function.Injective (algebraMap ℚ B) := (algebraMap ℚ B).injective
  have up : ∀ y : L, IsAlgebraic ℚ y → IsAlgebraic B y := by
    intro y hy
    first
    | exact hy.extendScalars hinj
    | exact hy.tower_top_of_injective hinj
    | exact IsAlgebraic.tower_top _ hy
    | exact hy.tower_top _
  have downL : ∀ y : L, IsAlgebraic ℚ (y : ℂ) → IsAlgebraic ℚ y := by
    intro y hy
    first
    | exact (isAlgebraic_algHom_iff L.val Subtype.val_injective).mp hy
    | exact (isAlgebraic_algHom_iff L.val L.val.toRingHom.injective).mp hy
    | exact IntermediateField.isAlgebraic_iff.mpr hy
  have amul : ∀ y w : L, IsAlgebraic B y → IsAlgebraic B w → IsAlgebraic B (y * w) := by
    intro y w h1 h2
    first
    | exact h1.mul h2
    | exact IsAlgebraic.mul h1 h2
    | exact (Subalgebra.algebraicClosure B L).mul_mem h1 h2
  have aadd : ∀ y w : L, IsAlgebraic B y → IsAlgebraic B w → IsAlgebraic B (y + w) := by
    intro y w h1 h2
    first
    | exact h1.add h2
    | exact IsAlgebraic.add h1 h2
    | exact (Subalgebra.algebraicClosure B L).add_mem h1 h2
  have ainv : ∀ y : L, IsAlgebraic B y → IsAlgebraic B y⁻¹ := by
    intro y h
    first
    | exact h.inv
    | exact IsAlgebraic.inv_iff.mpr h
    | exact (IsAlgebraic.inv_iff).2 h
  have hαalg : IsAlgebraic B α := by
    have e : algebraMap B L ⟨α, hαB⟩ = α := by first | rfl | simp
    rw [← e]; exact isAlgebraic_algebraMap _
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField ℚ ℂ,
      ∀ x, x ∈ M ↔ ∃ y : L, (y : ℂ) = x ∧ IsAlgebraic B y :=
    ⟨{ carrier := {x | ∃ y : L, (y : ℂ) = x ∧ IsAlgebraic B y}
       mul_mem' := by
         rintro x w ⟨y, rfl, hy⟩ ⟨v, rfl, hv⟩
         exact ⟨y * v, rfl, amul y v hy hv⟩
       one_mem' := ⟨1, rfl, isAlgebraic_one⟩
       add_mem' := by
         rintro x w ⟨y, rfl, hy⟩ ⟨v, rfl, hv⟩
         exact ⟨y + v, rfl, aadd y v hy hv⟩
       zero_mem' := ⟨0, rfl, isAlgebraic_zero⟩
       algebraMap_mem' := fun r =>
         ⟨algebraMap ℚ L r, by first | rfl | simp, up _ (isAlgebraic_algebraMap r)⟩
       inv_mem' := by
         rintro x ⟨y, rfl, hy⟩
         exact ⟨y⁻¹, rfl, ainv y hy⟩ }, fun x => Iff.rfl⟩
  have hLM : L ≤ M := by
    rw [hL, IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | hx
    · exact (hM _).mpr ⟨α, hα, hαalg⟩
    · have hxL : x ∈ L := by
        rw [hL]; exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ hx)
      exact (hM _).mpr ⟨⟨x, hxL⟩, rfl, up ⟨x, hxL⟩ (downL ⟨x, hxL⟩ (hT x hx))⟩
  have hall : ∀ y : L, IsAlgebraic B y := by
    intro y
    obtain ⟨y', hy', hyalg⟩ := (hM _).mp (hLM y.2)
    have hyy : y' = y := Subtype.ext hy'
    rw [← hyy]; exact hyalg
  have hIA : Algebra.IsAlgebraic B L := ⟨hall⟩
  subst hB
  haveI := hIA
  have htr : Algebra.trdeg ℚ L ≤ Cardinal.mk ({α} : Set L) := by
    first
    | exact Algebra.trdeg_le_cardinalMk
    | exact Algebra.trdeg_le_cardinalMk (alg := hIA)
    | exact Algebra.trdeg_le_cardinalMk (R := ℚ) (A := L) (s := ({α} : Set L)) (alg := hIA)
    | exact AlgebraicIndependent.trdeg_le_cardinalMk (alg := hIA)
    | exact IsTranscendenceBasis.trdeg_le_cardinalMk (alg := hIA)
    | exact Algebra.IsAlgebraic.trdeg_le_cardinalMk (alg := hIA)
    | exact _root_.trdeg_le_cardinalMk (alg := hIA)
    | (obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := ℚ) ({α} : Set L)
       first
       | (rw [← htb.cardinalMk_eq_trdeg]; exact Cardinal.mk_le_mk_of_subset hts)
       | (rw [← htb.lift_cardinalMk_eq_trdeg, Cardinal.lift_id]
          exact Cardinal.mk_le_mk_of_subset hts))
  have hle : Cardinal.mk (Fin 2) ≤ Cardinal.mk ({α} : Set L) :=
    le_trans hg.cardinalMk_le_trdeg htr
  rw [Cardinal.mk_fin, Cardinal.mk_singleton] at hle
  have h21 : (2 : ℕ) ≤ 1 := by
    first
    | exact_mod_cast hle
    | exact Cardinal.natCast_le.mp (by simpa using hle)
  omega

theorem linIndep_one_piI : LinearIndependent ℚ ![(1 : ℂ), (Real.pi : ℂ) * Complex.I] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [Real.pi_ne_zero] at hre him
  exact ⟨hre, him⟩

theorem isAlgebraic_I_rat : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp [Complex.I_sq]

theorem main : Hypothesis → Result := by
  intro hyp
  obtain ⟨f, hfK, hfind⟩ := hyp 2 ![(1 : ℂ), (Real.pi : ℂ) * Complex.I] linIndep_one_piI
  have gen : ∀ T : Set ℂ, (∀ x ∈ T, IsAlgebraic ℚ x) →
      (∀ L : IntermediateField ℚ ℂ, (Real.pi : ℂ) * Complex.I ∈ L → (∀ x ∈ T, x ∈ L) →
        Complex.exp 1 ∈ L) → False := by
    intro T hT he
    obtain ⟨L, hL⟩ : ∃ L : IntermediateField ℚ ℂ,
        L = IntermediateField.adjoin ℚ (insert ((Real.pi : ℂ) * Complex.I) T) := ⟨_, rfl⟩
    have ha : (Real.pi : ℂ) * Complex.I ∈ L := by
      rw [hL]; exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hTL : ∀ x ∈ T, x ∈ L := by
      intro x hx
      rw [hL]; exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ hx)
    have heL := he L ha hTL
    have hexp : Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ L := by
      rw [Complex.exp_pi_mul_I]; exact neg_mem (one_mem L)
    have hKL : IntermediateField.adjoin ℚ
        (schanuelGens ![(1 : ℂ), (Real.pi : ℂ) * Complex.I]) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · fin_cases j
        · exact one_mem L
        · exact ha
      · fin_cases j
        · exact heL
        · exact hexp
    exact trdeg_one_bound _ T hT L hL f (fun i => hKL (hfK i)) hfind
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · intro halg
    apply gen {(Real.pi : ℂ) + Complex.exp 1, Complex.I}
    · intro x hx
      rcases hx with rfl | rfl
      · exact halg
      · exact isAlgebraic_I_rat
    · intro L ha hT
      have hc := hT _ (Set.mem_insert _ _)
      have hI := hT _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have heq : Complex.exp 1 =
          ((Real.pi : ℂ) + Complex.exp 1) + Complex.I * ((Real.pi : ℂ) * Complex.I) := by
        linear_combination (-(Real.pi : ℂ)) * Complex.I_sq
      rw [heq]
      exact add_mem hc (mul_mem hI ha)
  · intro halg
    apply gen {(Real.pi : ℂ) * Complex.exp 1, Complex.I}
    · intro x hx
      rcases hx with rfl | rfl
      · exact halg
      · exact isAlgebraic_I_rat
    · intro L ha hT
      have hd := hT _ (Set.mem_insert _ _)
      have hI := hT _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hπL : (Real.pi : ℂ) ∈ L := by
        have hπ : (Real.pi : ℂ) = -(Complex.I * ((Real.pi : ℂ) * Complex.I)) := by
          linear_combination (Real.pi : ℂ) * Complex.I_sq
        rw [hπ]; exact neg_mem (mul_mem hI ha)
      have heq : Complex.exp 1 = ((Real.pi : ℂ) * Complex.exp 1) * ((Real.pi : ℂ))⁻¹ := by
        rw [mul_comm (Real.pi : ℂ) (Complex.exp 1), mul_inv_cancel_right₀ hπ0]
      rw [heq]
      exact mul_mem hd (inv_mem hπL)
