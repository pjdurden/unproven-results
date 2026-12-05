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
/-- Every bounded operator on any complex Hilbert space of dimension at least 2
(finite or infinite, separable or not) has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    1 < Module.rank ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Proof
lemma isp_finite_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (hr : 1 < Module.rank ℂ H) (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H,
      IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  haveI : Nontrivial H := rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hr)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T : H →ₗ[ℂ] H)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨ℂ ∙ v, Submodule.closed_of_finiteDimensional _, ?_, ?_, ?_⟩
  · intro h
    exact hv.2 ((Submodule.span_singleton_eq_bot).mp h)
  · intro h
    have h2 : Module.rank ℂ (⊤ : Submodule ℂ H) ≤ 1 := by
      rw [← h]
      simpa using rank_span_le (R := ℂ) ({v} : Set H)
    rw [rank_top] at h2
    exact absurd hr (not_lt.mpr h2)
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hTv : T v = μ • v := hv.apply_eq_smul
    rw [map_smul, hTv]
    exact Submodule.smul_mem _ a (Submodule.smul_mem _ μ (Submodule.mem_span_singleton_self v))

lemma isp_nonsep_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hs : ¬ TopologicalSpace.SeparableSpace H) (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H,
      IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  have hnt : Nontrivial H := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hs ⟨⟨{0}, Set.countable_singleton 0, fun y => by
      rw [Subsingleton.elim y 0]; exact subset_closure rfl⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)
  refine ⟨S.topologicalClosure, S.isClosed_topologicalClosure, ?_, ?_, ?_⟩
  · intro h
    apply hx
    have hxS : x ∈ S.topologicalClosure :=
      S.le_topologicalClosure (Submodule.subset_span ⟨0, by simp⟩)
    rw [h] at hxS
    exact (Submodule.mem_bot ℂ).mp hxS
  · intro h
    apply hs
    have hsep : TopologicalSpace.IsSeparable (S : Set H) :=
      (Set.countable_range _).isSeparable.span
    have hcl : TopologicalSpace.IsSeparable (S.topologicalClosure : Set H) := by
      rw [Submodule.topologicalClosure_coe]; exact hsep.closure
    rw [h, Submodule.top_coe] at hcl
    exact TopologicalSpace.isSeparable_univ_iff.mp hcl
  · intro y hy
    have hle : S ≤ S.comap (T : H →ₗ[ℂ] H) := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      show T ((T ^ n) x) ∈ S
      have hpow : T ((T ^ n) x) = (T ^ (n + 1)) x := by
        rw [pow_succ', ContinuousLinearMap.mul_apply]
      rw [hpow]
      exact Submodule.subset_span ⟨n + 1, rfl⟩
    have hmaps : Set.MapsTo T (S : Set H) (S : Set H) := by
      intro z hz
      exact Submodule.mem_comap.mp (hle hz)
    have hy' : y ∈ closure (S : Set H) := by
      rw [← Submodule.topologicalClosure_coe]; exact hy
    have h1 : T y ∈ closure (S : Set H) := map_mem_closure T.continuous hy' hmaps
    have h2 : T y ∈ (S.topologicalClosure : Set H) := by
      rw [Submodule.topologicalClosure_coe]; exact h1
    exact h2

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ hr T
  by_cases hfin : FiniteDimensional ℂ H
  · haveI := hfin
    exact isp_finite_case hr T
  · by_cases hsep : TopologicalSpace.SeparableSpace H
    · haveI := hsep
      exact hyp H hfin T
    · exact isp_nonsep_case hsep T

theorem reverse : Result → Hypothesis := by
  intro hr H _ _ _ _ hfin T
  apply hr H _ T
  have hnot : ¬ Module.rank ℂ H < Cardinal.aleph0 :=
    fun h => hfin (Module.rank_lt_aleph0_iff.mp h)
  exact lt_of_lt_of_le Cardinal.one_lt_aleph0 (not_lt.mp hnot)
