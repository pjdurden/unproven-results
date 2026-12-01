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
/-- Every bounded operator on every infinite-dimensional complex Hilbert space
(separable or not) has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ hfin T
  have hnt : ∃ x : H, x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hfin
    haveI : Subsingleton H := ⟨fun a b => by rw [hcon a, hcon b]⟩
    first
      | infer_instance
      | exact ⟨⟨∅, by ext y; simp [hcon y]⟩⟩
  by_cases hsep : TopologicalSpace.SeparableSpace H
  · haveI := hsep
    exact hyp H hfin T
  · obtain ⟨x, hx⟩ := hnt
    obtain ⟨S, hS⟩ : ∃ S : Set H, S = Set.range (fun n : ℕ => (T ^ n) x) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ H, W = Submodule.span ℂ S := ⟨_, rfl⟩
    have hxS : x ∈ S := by
      rw [hS]
      exact ⟨0, by simp⟩
    have hxW : x ∈ W := by
      rw [hW]
      exact Submodule.subset_span hxS
    refine ⟨W.topologicalClosure, W.isClosed_topologicalClosure, ?_, ?_, ?_⟩
    · intro h
      apply hx
      have hxV : x ∈ W.topologicalClosure := W.le_topologicalClosure hxW
      rw [h] at hxV
      exact (Submodule.mem_bot ℂ).1 hxV
    · intro hV
      apply hsep
      have hSc : S.Countable := by
        rw [hS]
        exact Set.countable_range _
      have hWs : TopologicalSpace.IsSeparable (W : Set H) := by
        rw [hW]
        exact hSc.isSeparable.span
      obtain ⟨c, hc, hsc⟩ := hWs
      have hcl : closure (W : Set H) ⊆ closure c := closure_minimal hsc isClosed_closure
      refine ⟨⟨c, hc, fun y => hcl ?_⟩⟩
      have hy : y ∈ W.topologicalClosure := Submodule.eq_top_iff'.1 hV y
      rw [← Submodule.topologicalClosure_coe]
      exact hy
    · intro y hy
      have hy' : y ∈ closure (W : Set H) := by
        rw [← Submodule.topologicalClosure_coe]
        exact hy
      have hle : W ≤ W.comap (T : H →ₗ[ℂ] H) := by
        rw [hW, Submodule.span_le, hS]
        rintro _ ⟨n, rfl⟩
        show T ((T ^ n) x) ∈ Submodule.span ℂ (Set.range (fun n : ℕ => (T ^ n) x))
        have hpow : T ((T ^ n) x) = (T ^ (n + 1)) x := by
          rw [pow_succ', ContinuousLinearMap.mul_apply]
        rw [hpow]
        exact Submodule.subset_span ⟨n + 1, rfl⟩
      have hmaps : Set.MapsTo T (W : Set H) (W : Set H) :=
        fun z hz => Submodule.mem_comap.1 (hle hz)
      have hmem := map_mem_closure T.continuous hy' hmaps
      rw [← Submodule.topologicalClosure_coe] at hmem
      exact hmem

theorem reverse : Result → Hypothesis := by
  intro hR H _ _ _ _ hfin T
  exact hR H hfin T
