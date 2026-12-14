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
admits nonzero vectors `x`, `y` such that all the moments `⟪T^n x, y⟫` vanish. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, ⟪(T ^ n) x, y⟫_ℂ = 0

-- @@ Proof
open scoped InnerProductSpace

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro H _ _ _ _ hH T
  obtain ⟨V, hVc, hVbot, hVtop, hVinv⟩ := hyp H hH T
  haveI : CompleteSpace V := hVc.completeSpace_coe
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVbot
  have hperp : Vᗮ ≠ ⊥ := by
    intro h
    exact hVtop (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨y, hyV, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  have hpow : ∀ n : ℕ, (T ^ n) x ∈ V := by
    intro n
    induction n with
    | zero => simpa using hxV
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact hVinv _ ih
  refine ⟨x, y, hx0, hy0, fun n => ?_⟩
  first
    | exact Submodule.inner_right_of_mem_orthogonal (hpow n) hyV
    | exact hyV _ (hpow n)
