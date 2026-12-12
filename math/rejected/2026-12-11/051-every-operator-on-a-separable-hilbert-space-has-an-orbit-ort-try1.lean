-- @@ Hyp
/-- The invariant subspace problem for Hilbert spaces: every bounded linear operator
on a separable, infinite-dimensional complex Hilbert space has a closed invariant
subspace other than `{0}` and the whole space. -/
def Hypothesis : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Stmt
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
has a nonzero vector `x` whose whole orbit is orthogonal to some nonzero vector `y`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H, ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, inner ℂ ((T ^ n) x) y = 0

-- @@ Proof
theorem orbit_mem {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) (hT : ∀ x ∈ V, T x ∈ V)
    {x : H} (hx : x ∈ V) (n : ℕ) : (T ^ n) x ∈ V := by
  induction n with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_apply]
    exact hx
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    exact hT _ ih

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ hfin T
  obtain ⟨V, hVc, hVb, hVt, hVT⟩ := hyp H hfin T
  haveI : CompleteSpace V := hVc.completeSpace_coe
  obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hVb
  have hperp : Submodule.orthogonal V ≠ ⊥ := by
    intro h
    exact hVt ((Submodule.orthogonal_eq_bot_iff).1 h)
  obtain ⟨y, hyV, hy0⟩ := (Submodule.ne_bot_iff _).1 hperp
  refine ⟨x, y, hx0, hy0, fun n => ?_⟩
  exact (Submodule.mem_orthogonal V y).1 hyV _ (orbit_mem T V hVT hxV n)

theorem reverse : Result → Hypothesis := by
  intro hres H _ _ _ _ hfin T
  obtain ⟨x, y, hx0, hy0, hxy⟩ := hres H hfin T
  let W : Submodule ℂ H :=
    { carrier := {z | ∀ n : ℕ, inner ℂ ((T ^ n) z) y = 0}
      add_mem' := by
        intro a b ha hb
        have ha' : ∀ n : ℕ, inner ℂ ((T ^ n) a) y = 0 := ha
        have hb' : ∀ n : ℕ, inner ℂ ((T ^ n) b) y = 0 := hb
        show ∀ n : ℕ, inner ℂ ((T ^ n) (a + b)) y = 0
        intro n
        rw [map_add, inner_add_left, ha' n, hb' n, add_zero]
      zero_mem' := by
        show ∀ n : ℕ, inner ℂ ((T ^ n) (0 : H)) y = 0
        intro n
        simp
      smul_mem' := by
        intro c a ha
        have ha' : ∀ n : ℕ, inner ℂ ((T ^ n) a) y = 0 := ha
        show ∀ n : ℕ, inner ℂ ((T ^ n) (c • a)) y = 0
        intro n
        rw [map_smul, inner_smul_left, ha' n, mul_zero] }
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · show IsClosed {z : H | ∀ n : ℕ, inner ℂ ((T ^ n) z) y = 0}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun n =>
      isClosed_eq ((T ^ n).continuous.inner continuous_const) continuous_const
  · intro h
    have hx : x ∈ W := hxy
    rw [h] at hx
    exact hx0 ((Submodule.mem_bot ℂ).1 hx)
  · intro h
    have hyW : y ∈ W := by
      rw [h]
      exact Submodule.mem_top
    have hy : ∀ n : ℕ, inner ℂ ((T ^ n) y) y = 0 := hyW
    have h0 := hy 0
    simp only [pow_zero, ContinuousLinearMap.one_apply, inner_self_eq_zero] at h0
    exact hy0 h0
  · intro z hz
    have hz' : ∀ n : ℕ, inner ℂ ((T ^ n) z) y = 0 := hz
    show ∀ n : ℕ, inner ℂ ((T ^ n) (T z)) y = 0
    intro n
    have := hz' (n + 1)
    rwa [pow_succ, ContinuousLinearMap.mul_apply] at this
