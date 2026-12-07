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
open scoped InnerProductSpace

/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
admits nonzero vectors `x`, `y` with all moments `⟪T^n x, y⟫` equal to zero. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, ⟪(T ^ n) x, y⟫_ℂ = 0

-- @@ Proof
open scoped InnerProductSpace

theorem pow_mem_of_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) (hV : ∀ x ∈ V, T x ∈ V) :
    ∀ n : ℕ, ∀ x ∈ V, (T ^ n) x ∈ V := by
  intro n
  induction n with
  | zero =>
    intro x hx
    first
      | simpa using hx
      | (rw [pow_zero]; exact hx)
  | succ n ih =>
    intro x hx
    first
      | (rw [pow_succ, ContinuousLinearMap.mul_apply]; exact ih _ (hV x hx))
      | (simp only [pow_succ, ContinuousLinearMap.coe_mul, Function.comp_apply];
         exact ih _ (hV x hx))

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro H _ _ _ _ hfin T
  obtain ⟨V, hVc, hVbot, hVtop, hVinv⟩ := hyp H hfin T
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVbot
  haveI hcomp : CompleteSpace V := hVc.completeSpace_coe
  have hperp : Vᗮ ≠ ⊥ := by
    intro h
    apply hVtop
    first
      | exact Submodule.orthogonal_eq_bot_iff.mp h
      | exact (Submodule.orthogonal_eq_bot_iff (K := V)).mp h
      | (rw [← Submodule.orthogonal_orthogonal V, h, Submodule.bot_orthogonal_eq_top])
  obtain ⟨y, hyV, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  refine ⟨x, y, hx0, hy0, fun n => ?_⟩
  have hmem : (T ^ n) x ∈ V := pow_mem_of_invariant T V hVinv n x hxV
  first
    | exact Submodule.inner_right_of_mem_orthogonal hmem hyV
    | exact hyV _ hmem
    | exact (Submodule.mem_orthogonal V y).mp hyV _ hmem
