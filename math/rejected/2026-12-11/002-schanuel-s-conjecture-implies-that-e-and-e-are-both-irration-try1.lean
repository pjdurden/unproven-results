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
/-- `e + π` and `e · π` are both irrational. -/
def Result : Prop :=
  Irrational (Real.exp 1 + Real.pi) ∧ Irrational (Real.exp 1 * Real.pi)

-- @@ Proof
theorem alg_of_mem (R : Subalgebra ℚ ℂ) {y : ℂ} (hy : y ∈ R) : IsAlgebraic R y :=
  isAlgebraic_algebraMap (⟨y, hy⟩ : R)

theorem alg_quad (R : Subalgebra ℚ ℂ) {w c2 c0 : ℂ} (h2 : c2 ∈ R) (h0 : c0 ∈ R)
    (hne : c2 ≠ 0) (h : c2 * w ^ 2 + c0 = 0) : IsAlgebraic R w := by
  refine ⟨Polynomial.C (⟨c2, h2⟩ : R) * Polynomial.X ^ 2 + Polynomial.C (⟨c0, h0⟩ : R), ?_, ?_⟩
  · intro hp
    apply hne
    have e0 := congrArg (fun p : Polynomial R => Polynomial.aeval (0 : ℂ) p) hp
    have e1 := congrArg (fun p : Polynomial R => Polynomial.aeval (1 : ℂ) p) hp
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_zero] at e0 e1
    have e0' : c2 * (0 : ℂ) ^ 2 + c0 = 0 := by
      first
        | exact e0
        | simpa using e0
    have e1' : c2 * (1 : ℂ) ^ 2 + c0 = 0 := by
      first
        | exact e1
        | simpa using e1
    linear_combination e1' - e0'
  · simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    exact h

theorem alg_div {R' : Type} [CommRing R'] [Algebra R' ℂ] (W : Subalgebra R' ℂ) {P Q : ℂ}
    (hP : P ∈ W) (hQ : Q ∈ W) : IsAlgebraic W (P / Q) := by
  by_cases hQ0 : Q = 0
  · rw [hQ0, div_zero]; exact isAlgebraic_zero
  refine ⟨Polynomial.C (⟨Q, hQ⟩ : W) * Polynomial.X - Polynomial.C (⟨P, hP⟩ : W), ?_, ?_⟩
  · intro hp
    apply hQ0
    have e0 := congrArg (fun p : Polynomial W => Polynomial.aeval (0 : ℂ) p) hp
    have e1 := congrArg (fun p : Polynomial W => Polynomial.aeval (1 : ℂ) p) hp
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero] at e0 e1
    have e0' : Q * (0 : ℂ) - P = 0 := by
      first
        | exact e0
        | simpa using e0
    have e1' : Q * (1 : ℂ) - P = 0 := by
      first
        | exact e1
        | simpa using e1
    linear_combination e1' - e0'
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    show Q * (P / Q) - P = 0
    have hq : Q * (P / Q) = P := by
      first
        | exact mul_div_cancel₀ P hQ0
        | (rw [mul_comm]; exact div_mul_cancel₀ P hQ0)
        | (field_simp; done)
        | (field_simp; ring)
    rw [hq, sub_self]

theorem alg_mono {R' : Type} [CommRing R'] [Algebra R' ℂ] (R : Subalgebra ℚ ℂ)
    (S : Subalgebra R' ℂ) (hle : ∀ y ∈ R, y ∈ S) {w : ℂ} (hw : IsAlgebraic R w) :
    IsAlgebraic S w := by
  let φ : R →+* S :=
    { toFun := fun r => ⟨r.1, hle r.1 r.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hinj : Function.Injective φ := by
    intro r s h
    apply Subtype.ext
    have h' := congrArg (fun x : S => (x : ℂ)) h
    exact h'
  obtain ⟨p, hp0, hpw⟩ := hw
  refine ⟨p.map φ, fun h => hp0 (Polynomial.map_injective φ hinj
    (by rw [h, Polynomial.map_zero])), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : (algebraMap S ℂ).comp φ = algebraMap R ℂ := RingHom.ext fun _ => rfl
  rw [hc, ← Polynomial.aeval_def]
  exact hpw

theorem alg_restrict (R1 : Subalgebra ℚ ℂ) (W : Subalgebra R1 ℂ)
    (hW : Algebra.IsAlgebraic R1 W) {y : ℂ} (hy : IsAlgebraic W y) : IsAlgebraic R1 y := by
  haveI := hW
  have hinj : Function.Injective (algebraMap R1 W) := fun r s h =>
    Subtype.ext (congrArg (fun w : W => (w : ℂ)) h)
  try haveI : NoZeroSMulDivisors R1 W := NoZeroSMulDivisors.of_algebraMap_injective hinj
  try haveI : FaithfulSMul R1 W := (faithfulSMul_iff_algebraMap_injective R1 W).mpr hinj
  first
    | exact hy.restrictScalars (R := R1)
    | exact hy.restrictScalars
    | exact IsAlgebraic.restrictScalars (R := R1) hy

theorem alg_adj {R0 : Subalgebra ℚ ℂ} {S : Set ℂ} (hS : ∀ s ∈ S, IsAlgebraic R0 s) :
    Algebra.IsAlgebraic R0 (Algebra.adjoin R0 S) := by
  first
    | exact (Subalgebra.isAlgebraic_iff _).mp (Algebra.isAlgebraic_adjoin_iff.mpr hS)
    | exact Subalgebra.isAlgebraic_iff.mp (Algebra.isAlgebraic_adjoin_iff.mpr hS)
    | exact (Subalgebra.isAlgebraic_iff (Algebra.adjoin R0 S)).1
        ((Algebra.isAlgebraic_adjoin_iff (R := R0)).2 hS)
    | exact Algebra.isAlgebraic_adjoin_iff.mpr hS

theorem alg_trans {a x b : ℂ} (hx : IsAlgebraic (Algebra.adjoin ℚ ({a} : Set ℂ)) x)
    (hb : IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) b) :
    IsAlgebraic (Algebra.adjoin ℚ ({a} : Set ℂ)) b := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin ℚ ({a} : Set ℂ))
      (Algebra.adjoin (Algebra.adjoin ℚ ({a} : Set ℂ)) ({x} : Set ℂ)) :=
    alg_adj (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hx)
  have hxT : x ∈ Algebra.adjoin (Algebra.adjoin ℚ ({a} : Set ℂ)) ({x} : Set ℂ) :=
    Algebra.subset_adjoin (R := Algebra.adjoin ℚ ({a} : Set ℂ)) (Set.mem_singleton x)
  have hle : ∀ y ∈ Algebra.adjoin ℚ ({x} : Set ℂ),
      y ∈ Algebra.adjoin (Algebra.adjoin ℚ ({a} : Set ℂ)) ({x} : Set ℂ) := by
    have hsub : Algebra.adjoin ℚ ({x} : Set ℂ) ≤
        (Algebra.adjoin (Algebra.adjoin ℚ ({a} : Set ℂ)) ({x} : Set ℂ)).restrictScalars ℚ := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hxT
    intro y hy
    exact hsub hy
  exact alg_restrict _ _ h1 (alg_mono _ _ hle hb)

theorem opt_iff {a : ℂ} (hu : AlgebraicIndependent ℚ (fun _ : Unit => a)) (b : ℂ) :
    AlgebraicIndependent ℚ (fun o : Option Unit => o.elim b (fun _ => a)) ↔
      Transcendental (Algebra.adjoin ℚ ({a} : Set ℂ)) b := by
  have h := hu.option_iff_transcendental b
  rw [Set.range_const] at h
  exact h

theorem exch {a x : ℂ} (hu : AlgebraicIndependent ℚ (fun _ : Unit => a))
    (hax : IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) a) :
    IsAlgebraic (Algebra.adjoin ℚ ({a} : Set ℂ)) x := by
  by_contra htx
  have hg : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim x (fun _ => a)) :=
    (opt_iff hu x).mpr htx
  have hσ : Function.Injective
      (fun o : Option Unit => o.elim (some ()) (fun _ => (none : Option Unit))) := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h
    all_goals first | rfl | simp at h
  have hcomp : (fun o : Option Unit => o.elim x (fun _ => a)) ∘
      (fun o : Option Unit => o.elim (some ()) (fun _ => (none : Option Unit))) =
      (fun o : Option Unit => o.elim a (fun _ => x)) := by
    funext o; cases o <;> rfl
  have hg' : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim a (fun _ => x)) := by
    have h := hg.comp _ hσ
    rw [hcomp] at h
    exact h
  have hxu : AlgebraicIndependent ℚ (fun _ : Unit => x) :=
    hg'.comp (fun _ : Unit => (some () : Option Unit)) (fun u v _ => Subsingleton.elim u v)
  exact (opt_iff hxu a).mp hg' hax

theorem no_two_indep {f : Fin 2 → ℂ} (hf : AlgebraicIndependent ℚ f) (x : ℂ)
    (h0 : IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) (f 0))
    (h1 : IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) (f 1)) : False := by
  have hu : AlgebraicIndependent ℚ (fun _ : Unit => f 0) :=
    hf.comp (fun _ : Unit => (0 : Fin 2)) (fun u v _ => Subsingleton.elim u v)
  have hτ : Function.Injective (fun o : Option Unit => o.elim (1 : Fin 2) (fun _ => 0)) := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h
    all_goals first | rfl | simp at h | exact absurd h (by decide)
  have hcomp : f ∘ (fun o : Option Unit => o.elim (1 : Fin 2) (fun _ => 0)) =
      (fun o : Option Unit => o.elim (f 1) (fun _ => f 0)) := by
    funext o; cases o <;> rfl
  have hfo : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim (f 1) (fun _ => f 0)) := by
    have h := hf.comp _ hτ
    rw [hcomp] at h
    exact h
  have hab : Transcendental (Algebra.adjoin ℚ ({f 0} : Set ℂ)) (f 1) :=
    (opt_iff hu (f 1)).mp hfo
  exact hab (alg_trans (exch hu h0) h1)

theorem kstep (R0 : Subalgebra ℚ ℂ) {S : Set ℂ} (hS : ∀ s ∈ S, IsAlgebraic R0 s) {y : ℂ}
    (hy : y ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic R0 y := by
  have hW : Algebra.IsAlgebraic R0 (Algebra.adjoin R0 S) := alg_adj hS
  have hsub : Set.range (algebraMap ℚ ℂ) ∪ S ⊆ ((Algebra.adjoin R0 S).toSubring : Set ℂ) := by
    apply Set.union_subset
    · rintro _ ⟨q, rfl⟩
      have h := (Algebra.adjoin R0 S).algebraMap_mem (algebraMap ℚ R0 q)
      first
        | (rw [← IsScalarTower.algebraMap_apply] at h; exact h)
        | exact h
        | simpa using h
    · intro s hs
      exact (Algebra.subset_adjoin (R := R0) hs : s ∈ Algebra.adjoin R0 S)
  have hy' : y ∈ (IntermediateField.adjoin ℚ S).toSubfield := hy
  rw [IntermediateField.adjoin_toSubfield] at hy'
  obtain ⟨P, hP, Q, hQ, rfl⟩ := Subfield.mem_closure_iff.mp hy'
  have hP' : P ∈ Algebra.adjoin R0 S := Subring.closure_le.mpr hsub hP
  have hQ' : Q ∈ Algebra.adjoin R0 S := Subring.closure_le.mpr hsub hQ
  exact alg_restrict R0 (Algebra.adjoin R0 S) hW (alg_div _ hP' hQ')

theorem lin_one_piI : LinearIndependent ℚ ![(1 : ℂ), (Real.pi : ℂ) * Complex.I] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  first
    | (rw [Rat.smul_def, Rat.smul_def] at hst
       have h1 := congrArg Complex.re hst
       have h2 := congrArg Complex.im hst
       simp [Real.pi_ne_zero] at h1 h2
       exact ⟨by simpa using h1, by simpa using h2⟩)
    | (have h1 := congrArg Complex.re hst
       have h2 := congrArg Complex.im hst
       simp [Real.pi_ne_zero] at h1 h2
       exact ⟨by simpa using h1, by simpa using h2⟩)

theorem no_quad (H : Hypothesis) {c2 c0 : ℂ}
    (h2 : c2 ∈ Algebra.adjoin ℚ ({Complex.exp 1} : Set ℂ))
    (h0 : c0 ∈ Algebra.adjoin ℚ ({Complex.exp 1} : Set ℂ)) (hne : c2 ≠ 0)
    (h : c2 * ((Real.pi : ℂ) * Complex.I) ^ 2 + c0 = 0) : False := by
  obtain ⟨f, hfK, hf⟩ := H 2 ![(1 : ℂ), (Real.pi : ℂ) * Complex.I] lin_one_piI
  have he : Complex.exp 1 ∈ Algebra.adjoin ℚ ({Complex.exp 1} : Set ℂ) :=
    Algebra.subset_adjoin (R := ℚ) (Set.mem_singleton _)
  have hS : ∀ s ∈ schanuelGens ![(1 : ℂ), (Real.pi : ℂ) * Complex.I],
      IsAlgebraic (Algebra.adjoin ℚ ({Complex.exp 1} : Set ℂ)) s := by
    intro s hs
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hs
    rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases i with ⟨_ | _ | k, hk⟩
      · change IsAlgebraic _ (1 : ℂ)
        exact alg_of_mem _ (one_mem _)
      · change IsAlgebraic _ ((Real.pi : ℂ) * Complex.I)
        exact alg_quad _ h2 h0 hne h
      · exact absurd hk (by omega)
    · rcases i with ⟨_ | _ | k, hk⟩
      · change IsAlgebraic _ (Complex.exp 1)
        exact alg_of_mem _ he
      · change IsAlgebraic _ (Complex.exp ((Real.pi : ℂ) * Complex.I))
        rw [Complex.exp_pi_mul_I]
        exact alg_of_mem _ (neg_mem (one_mem _))
      · exact absurd hk (by omega)
  exact no_two_indep hf (Complex.exp 1) (kstep _ hS (hfK 0)) (kstep _ hS (hfK 1))

theorem main : Hypothesis → Result := by
  intro H
  have he : Complex.exp 1 ∈ Algebra.adjoin ℚ ({Complex.exp 1} : Set ℂ) :=
    Algebra.subset_adjoin (R := ℚ) (Set.mem_singleton _)
  have hq : ∀ q : ℚ, (q : ℂ) ∈ Algebra.adjoin ℚ ({Complex.exp 1} : Set ℂ) := by
    intro q
    have h := (Algebra.adjoin ℚ ({Complex.exp 1} : Set ℂ)).algebraMap_mem q
    first
      | (rw [eq_ratCast] at h; exact h)
      | simpa using h
      | exact h
  constructor
  · rintro ⟨q, hq'⟩
    have hc : Complex.exp 1 + (Real.pi : ℂ) = (q : ℂ) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) hq'
      push_cast at this
      linear_combination -this
    refine no_quad H (c2 := 1) (c0 := ((q : ℂ) - Complex.exp 1) ^ 2)
      (one_mem _) (pow_mem (sub_mem (hq q) he) 2) one_ne_zero ?_
    linear_combination (Real.pi : ℂ) ^ 2 * Complex.I_sq
      - ((q : ℂ) - Complex.exp 1 + (Real.pi : ℂ)) * hc
  · rintro ⟨q, hq'⟩
    have hc : Complex.exp 1 * (Real.pi : ℂ) = (q : ℂ) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) hq'
      push_cast at this
      linear_combination -this
    refine no_quad H (c2 := Complex.exp 1 ^ 2) (c0 := (q : ℂ) ^ 2)
      (pow_mem he 2) (pow_mem (hq q) 2) (pow_ne_zero 2 (Complex.exp_ne_zero 1)) ?_
    linear_combination Complex.exp 1 ^ 2 * (Real.pi : ℂ) ^ 2 * Complex.I_sq
      - (Complex.exp 1 * (Real.pi : ℂ) + (q : ℂ)) * hc
