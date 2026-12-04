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
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    1 < Module.rank ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Proof
lemma finite_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (hrank : 1 < Module.rank ℂ H) (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H, IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  haveI : Nontrivial H := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hrank)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T : H →ₗ[ℂ] H)
  obtain ⟨v, hv0, hT⟩ : ∃ v : H, v ≠ 0 ∧ T v = μ • v := by
    obtain ⟨v, hv, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ)
    exact ⟨v, hv0, Module.End.mem_eigenspace_iff.mp hv⟩
  refine ⟨Submodule.span ℂ {v}, Submodule.closed_of_finiteDimensional _, ?_, ?_, ?_⟩
  · intro h
    exact hv0 (Submodule.span_singleton_eq_bot.mp h)
  · intro hV
    have h1 : Module.rank ℂ (Submodule.span ℂ ({v} : Set H)) ≤ 1 := by
      have := rank_span_le (R := ℂ) ({v} : Set H)
      simpa [Cardinal.mk_singleton] using this
    rw [hV, rank_top] at h1
    exact (not_lt.mpr h1) hrank
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hT, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

lemma nonsep_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hsepH : ¬ TopologicalSpace.SeparableSpace H) (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H, IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hsepH ⟨⟨{0}, Set.countable_singleton _, fun y => by
      rw [Subsingleton.elim y 0]
      exact subset_closure (Set.mem_singleton 0)⟩⟩
  obtain ⟨x, hx0⟩ := exists_ne (0 : H)
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule ℂ H,
      S = Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) := ⟨_, rfl⟩
  have hS : S ≤ S.comap (T : H →ₗ[ℂ] H) := by
    rw [hSdef, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    show T ((T ^ n) x) ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)
    have h' : T ((T ^ n) x) = (T ^ (n + 1)) x := by
      rw [pow_succ', ContinuousLinearMap.mul_apply]
    rw [h']
    exact Submodule.subset_span ⟨n + 1, rfl⟩
  have hxS : x ∈ S := by
    rw [hSdef]
    exact Submodule.subset_span ⟨0, by simp⟩
  have hsep : TopologicalSpace.IsSeparable (S : Set H) := by
    rw [hSdef]
    exact (Set.countable_range fun n : ℕ => (T ^ n) x).isSeparable.span
  refine ⟨S.topologicalClosure, Submodule.isClosed_topologicalClosure S, ?_, ?_, ?_⟩
  · intro h
    have hxV : x ∈ S.topologicalClosure := Submodule.le_topologicalClosure S hxS
    rw [h] at hxV
    exact hx0 ((Submodule.mem_bot ℂ).mp hxV)
  · intro hV
    obtain ⟨c, hc, hsub⟩ := hsep
    apply hsepH
    refine TopologicalSpace.isSeparable_univ_iff.mp ⟨c, hc, fun y _ => ?_⟩
    have hy : y ∈ (S.topologicalClosure : Set H) := by
      rw [hV]
      exact Submodule.mem_top
    rw [Submodule.topologicalClosure_coe] at hy
    exact closure_minimal hsub isClosed_closure hy
  · intro y hy
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy ⊢
    exact map_mem_closure T.continuous hy (fun z hz => by
      have := hS hz
      exact this)

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro H _ _ _ hrank T
  by_cases hfin : FiniteDimensional ℂ H
  · exact finite_case hrank T
  by_cases hsep : TopologicalSpace.SeparableSpace H
  · haveI := hsep
    exact hyp H hfin T
  · exact nonsep_case hsep T

theorem reverse : Result → Hypothesis := by
  intro hres
  unfold Hypothesis
  intro H _ _ _ _ hfin T
  have hge : Cardinal.aleph0 ≤ Module.rank ℂ H := by
    apply not_lt.mp
    intro h
    apply hfin
    first
    | exact Module.rank_lt_aleph0_iff.mp h
    | exact Module.finite_of_rank_lt_aleph0 h
    | exact FiniteDimensional.of_rank_lt_aleph0 h
    | exact FiniteDimensional.finiteDimensional_of_rank_lt_aleph0 h
    | exact Module.Finite.of_rank_lt_aleph0 h
  have hrank : 1 < Module.rank ℂ H :=
    lt_of_lt_of_le Cardinal.one_lt_aleph0 hge
  exact hres H hrank T
