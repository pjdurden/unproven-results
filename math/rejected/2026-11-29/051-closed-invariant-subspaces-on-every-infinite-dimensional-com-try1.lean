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
/-- Every bounded operator on any infinite-dimensional complex Hilbert space
(no separability assumed) has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Proof
lemma orbit_span_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) :
    ∀ y ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x),
      T y ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) := by
  intro y hy
  have hle : Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) ≤
      (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).comap (T : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    show T ((T ^ n) x) ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)
    have h1 : T ((T ^ n) x) = (T ^ (n + 1)) x := by
      rw [pow_succ', ContinuousLinearMap.mul_apply]
    rw [h1]
    exact Submodule.subset_span ⟨n + 1, rfl⟩
  exact hle hy

lemma closure_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (S : Submodule ℂ H) (hS : ∀ y ∈ S, T y ∈ S) :
    ∀ y ∈ S.topologicalClosure, T y ∈ S.topologicalClosure := by
  intro y hy
  have hmaps : Set.MapsTo T (S : Set H) (S : Set H) := by
    intro z hz
    exact hS z hz
  have hy' : y ∈ closure (S : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hy
  have h := map_mem_closure T.continuous hy' hmaps
  rw [← Submodule.topologicalClosure_coe] at h
  exact h

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ hinf T
  by_cases hsep : TopologicalSpace.SeparableSpace H
  · exact @hyp H _ _ _ hsep hinf T
  · have hne : ∃ x : H, x ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hsep
      rw [← TopologicalSpace.isSeparable_univ_iff]
      refine (Set.countable_singleton (0 : H)).isSeparable.mono ?_
      intro y _
      exact Set.mem_singleton_iff.mpr (hcon y)
    obtain ⟨x, hx⟩ := hne
    have hinv := orbit_span_invariant T x
    refine ⟨(Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure,
      Submodule.isClosed_topologicalClosure _, ?_, ?_, closure_invariant T _ hinv⟩
    · intro hbot
      apply hx
      have hmem : x ∈
          (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
      rw [hbot] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem
    · intro htop
      apply hsep
      rw [← TopologicalSpace.isSeparable_univ_iff]
      have hsepV : TopologicalSpace.IsSeparable
          ((Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure
            : Set H) := by
        rw [Submodule.topologicalClosure_coe]
        exact ((Set.countable_range (fun n : ℕ => (T ^ n) x)).isSeparable.span).closure
      rw [htop, Submodule.top_coe] at hsepV
      exact hsepV

theorem reverse : Result → Hypothesis := by
  intro h H _ _ _ _ hinf T
  exact h H hinf T
