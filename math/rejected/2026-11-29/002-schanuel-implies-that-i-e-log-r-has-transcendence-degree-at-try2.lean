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
/-- The field `ℚ(i, e, π, log r)` inside `ℂ`, for a rational number `r`. -/
def piField (r : ℚ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    ({Complex.I, Complex.exp 1, (Real.pi : ℂ), ((Real.log (r : ℝ) : ℝ) : ℂ)} : Set ℂ)

/-- For every positive rational `r ≠ 1`, the field `ℚ(i, e, π, log r)` has transcendence
degree at least `3` over `ℚ`; equivalently `e`, `π`, `log r` are algebraically independent. -/
def Result : Prop :=
  ∀ r : ℚ, 0 < r → r ≠ 1 → (3 : Cardinal) ≤ Algebra.trdeg ℚ (piField r)

-- @@ Proof
lemma isAlg_rat (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := by
  have h : IsAlgebraic ℚ (algebraMap ℚ ℂ q) := isAlgebraic_algebraMap q
  rwa [eq_ratCast (algebraMap ℚ ℂ) q] at h

lemma transc_of_hyp (h : Hypothesis) (w : ℂ) (hw : w ≠ 0)
    (hwexp : IsAlgebraic ℚ (Complex.exp w)) : Transcendental ℚ w := by
  show ¬ IsAlgebraic ℚ w
  intro hwalg
  have hli : LinearIndependent ℚ (![w] : Fin 1 → ℂ) := by
    first
    | exact (linearIndependent_unique_iff _).2 (by simpa using hw)
    | (rw [Fintype.linearIndependent_iff]
       intro g hg i
       have hi : i = 0 := Subsingleton.elim _ _
       subst hi
       simpa [hw] using hg)
  obtain ⟨f, hf, hind⟩ := h 1 ![w] hli
  have hS : ∀ x ∈ schanuelGens (![w] : Fin 1 → ℂ), IsIntegral ℚ x := by
    intro x hx
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simpa using hwalg.isIntegral
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simpa using hwexp.isIntegral
  have hAlg : Algebra.IsAlgebraic ℚ
      (IntermediateField.adjoin ℚ (schanuelGens (![w] : Fin 1 → ℂ))) :=
    IntermediateField.isAlgebraic_adjoin hS
  have h1 : IsAlgebraic ℚ
      (⟨f 0, hf 0⟩ : IntermediateField.adjoin ℚ (schanuelGens (![w] : Fin 1 → ℂ))) :=
    hAlg.isAlgebraic _
  have hint : IsIntegral ℚ
      (⟨f 0, hf 0⟩ : IntermediateField.adjoin ℚ (schanuelGens (![w] : Fin 1 → ℂ))) :=
    h1.isIntegral
  have h2 : IsIntegral ℚ
      ((IntermediateField.adjoin ℚ (schanuelGens (![w] : Fin 1 → ℂ))).val
        ⟨f 0, hf 0⟩) :=
    hint.map (IntermediateField.adjoin ℚ (schanuelGens (![w] : Fin 1 → ℂ))).val
  exact (hind.transcendental 0) h2.isAlgebraic

theorem main : Hypothesis → Result := by
  intro h r hr0 hr1
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hr1R : (r : ℝ) ≠ 1 := by exact_mod_cast hr1
  have hlog0 : Real.log (r : ℝ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hrR hr1R
  have hexpL : Complex.exp ((Real.log (r : ℝ) : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hrR]
    first | norm_cast | simp | exact Complex.ofReal_ratCast r
  have LTrans : Transcendental ℚ ((Real.log (r : ℝ) : ℝ) : ℂ) :=
    transc_of_hyp h _ (by exact_mod_cast hlog0) (by rw [hexpL]; exact isAlg_rat r)
  -- linear independence of 1, log r, π i over ℚ
  have hli : LinearIndependent ℚ
      (![1, ((Real.log (r : ℝ) : ℝ) : ℂ), (Real.pi : ℂ) * Complex.I] : Fin 3 → ℂ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : (g 0 : ℂ) + (g 1 : ℂ) * ((Real.log (r : ℝ) : ℝ) : ℂ)
        + (g 2 : ℂ) * ((Real.pi : ℂ) * Complex.I) = 0 := by
      first
      | simpa [Fin.sum_univ_three, Rat.smul_def] using hg
      | simpa [Fin.sum_univ_three, Algebra.smul_def] using hg
      | (rw [Fin.sum_univ_three] at hg; simpa [Rat.smul_def] using hg)
    have h2 : g 2 = 0 := by
      have := congrArg Complex.im key
      simp [Real.pi_ne_zero] at this
      first
      | exact this
      | exact_mod_cast this
      | (rcases this with h | h
         · exact_mod_cast h
         · exact absurd h Real.pi_ne_zero)
    have hre : (g 0 : ℝ) + (g 1 : ℝ) * Real.log (r : ℝ) = 0 := by
      have := congrArg Complex.re key
      simpa using this
    have h1 : g 1 = 0 := by
      by_contra hne
      have hne' : (g 1 : ℝ) ≠ 0 := by exact_mod_cast hne
      have hq : Real.log (r : ℝ) = -(g 0 : ℝ) / (g 1 : ℝ) := by
        rw [eq_div_iff hne']
        linear_combination hre
      have hlogq : ((Real.log (r : ℝ) : ℝ) : ℂ) = (((-(g 0) / g 1 : ℚ)) : ℂ) := by
        rw [hq]
        first | norm_cast | (push_cast; ring) | simp
      exact LTrans (by rw [hlogq]; exact isAlg_rat _)
    have h0 : g 0 = 0 := by
      rw [h1] at hre
      simp at hre
      first | exact hre | exact_mod_cast hre
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  -- membership facts in ℚ(i, e, π, log r)
  have mem : ∀ y ∈ ({Complex.I, Complex.exp 1, (Real.pi : ℂ),
      ((Real.log (r : ℝ) : ℝ) : ℂ)} : Set ℂ), y ∈ piField r :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hI : Complex.I ∈ piField r := mem _ (Set.mem_insert _ _)
  have hE : Complex.exp 1 ∈ piField r :=
    mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hP : (Real.pi : ℂ) ∈ piField r :=
    mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hLm : ((Real.log (r : ℝ) : ℝ) : ℂ) ∈ piField r :=
    mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hR : (r : ℂ) ∈ piField r := by
    first
    | (have := (piField r).algebraMap_mem r
       rwa [eq_ratCast (algebraMap ℚ ℂ) r] at this)
    | simpa using (piField r).algebraMap_mem r
  have hsub : IntermediateField.adjoin ℚ
      (schanuelGens
        (![1, ((Real.log (r : ℝ) : ℝ) : ℂ), (Real.pi : ℂ) * Complex.I] : Fin 3 → ℂ))
      ≤ piField r := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [schanuelGens, Set.mem_union, Set.mem_range] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · fin_cases i
      · show (1 : ℂ) ∈ piField r
        exact (piField r).one_mem
      · show ((Real.log (r : ℝ) : ℝ) : ℂ) ∈ piField r
        exact hLm
      · show (Real.pi : ℂ) * Complex.I ∈ piField r
        exact (piField r).mul_mem hP hI
    · fin_cases i
      · show Complex.exp 1 ∈ piField r
        exact hE
      · show Complex.exp ((Real.log (r : ℝ) : ℝ) : ℂ) ∈ piField r
        rw [hexpL]
        exact hR
      · show Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ piField r
        rw [Complex.exp_pi_mul_I]
        exact (piField r).neg_mem (piField r).one_mem
  -- apply the hypothesis with n = 3
  obtain ⟨f, hf, hind⟩ := h 3 _ hli
  have hfK : ∀ i, f i ∈ piField r := fun i => hsub (hf i)
  let f' : Fin 3 → piField r := fun i => ⟨f i, hfK i⟩
  have hind' : AlgebraicIndependent ℚ f' := by
    first
    | exact AlgebraicIndependent.of_comp (piField r).val hind
    | (apply AlgebraicIndependent.of_comp (piField r).val
       convert hind)
  calc (3 : Cardinal) = Cardinal.mk (Fin 3) := by simp
    _ ≤ Algebra.trdeg ℚ (piField r) := hind'.cardinalMk_le_trdeg
