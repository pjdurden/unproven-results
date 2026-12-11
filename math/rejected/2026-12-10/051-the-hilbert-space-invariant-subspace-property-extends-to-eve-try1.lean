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
/-- Every bounded operator on any complex Hilbert space of dimension greater than one
has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    1 < Module.rank ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Proof
lemma isp_finite_case (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (hrank : 1 < Module.rank ℂ H)
    (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H,
      IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  have : Nontrivial H := by
    first
    | exact rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hrank)
    | exact Module.rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hrank)
    | (by_contra hn
       apply absurd hrank
       have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hn
       have htb : (⊤ : Submodule ℂ H) = ⊥ :=
         eq_bot_iff.mpr (fun y _ => (Submodule.mem_bot ℂ).mpr (Subsingleton.elim y 0))
       rw [← rank_top, htb, rank_bot]
       exact not_lt.mpr zero_le_one)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T : H →ₗ[ℂ] H)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : T v = μ • v := by
    first
    | exact hv.apply_eq_smul
    | exact Module.End.mem_eigenspace_iff.mp hv.1
  have hv0 : v ≠ 0 := by
    first
    | exact hv.2
    | exact hv.ne_zero
    | exact hv.right
  refine ⟨Submodule.span ℂ {v}, ?_, ?_, ?_, ?_⟩
  · first
    | exact Submodule.isClosed_of_finiteDimensional _
    | exact Submodule.closed_of_finiteDimensional _
  · intro h
    exact hv0 (Submodule.span_singleton_eq_bot.mp h)
  · intro h
    have h1 : Module.rank ℂ (Submodule.span ℂ ({v} : Set H)) ≤ 1 := by
      first
      | (rw [← Module.finrank_eq_rank, finrank_span_singleton hv0]; norm_num)
      | (rw [← finrank_eq_rank, finrank_span_singleton hv0]; norm_num)
      | (have h2 := rank_span_le (R := ℂ) ({v} : Set H)
         simpa using h2)
      | (have h2 := Submodule.rank_span_le (R := ℂ) ({v} : Set H)
         simpa using h2)
    rw [h, rank_top] at h1
    exact absurd hrank (not_lt.mpr h1)
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hTv, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * μ, rfl⟩

lemma isp_nonsep_case (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hs : ¬ TopologicalSpace.SeparableSpace H) (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H,
      IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  have hx : ∃ x : H, x ≠ 0 := by
    by_contra hne
    push_neg at hne
    apply hs
    apply TopologicalSpace.isSeparable_univ_iff.mp
    exact (Set.countable_singleton (0 : H)).isSeparable.mono (fun y _ => hne y)
  obtain ⟨x, hx0⟩ := hx
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℂ H,
      S = Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x) := ⟨_, rfl⟩
  have hle : S ≤ S.comap (T : H →ₗ[ℂ] H) := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    apply Submodule.mem_comap.mpr
    apply Submodule.subset_span
    refine ⟨n + 1, ?_⟩
    exact Function.iterate_succ_apply' (⇑T) n x
  refine ⟨S.topologicalClosure, S.isClosed_topologicalClosure, ?_, ?_, ?_⟩
  · intro h
    have hxS : x ∈ S.topologicalClosure := by
      apply S.le_topologicalClosure
      rw [hS]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [h, Submodule.mem_bot] at hxS
    exact hx0 hxS
  · intro h
    apply hs
    apply TopologicalSpace.isSeparable_univ_iff.mp
    have hsep : TopologicalSpace.IsSeparable (S.topologicalClosure : Set H) := by
      rw [Submodule.topologicalClosure_coe, hS]
      exact TopologicalSpace.IsSeparable.closure
        (TopologicalSpace.IsSeparable.span (R := ℂ) (Set.countable_range _).isSeparable)
    rw [h] at hsep
    rw [Submodule.top_coe] at hsep
    exact hsep
  · intro y hy
    have hcl : closure (S : Set H) ⊆ (⇑T) ⁻¹' closure (S : Set H) :=
      closure_minimal (fun z hz => subset_closure (Submodule.mem_comap.mp (hle hz)))
        (isClosed_closure.preimage T.continuous)
    have hy' : y ∈ closure (S : Set H) := hy
    exact hcl hy'

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ hrank T
  by_cases hfd : FiniteDimensional ℂ H
  · have := hfd
    exact isp_finite_case H hrank T
  · by_cases hs : TopologicalSpace.SeparableSpace H
    · have := hs
      exact hyp H hfd T
    · exact isp_nonsep_case H hs T

theorem reverse : Result → Hypothesis := by
  intro hR H _ _ _ _ hfin T
  refine hR H ?_ T
  have h : ¬ Module.rank ℂ H < Cardinal.aleph0 := by
    intro h
    apply hfin
    exact Module.rank_lt_aleph0_iff.mp h
  exact lt_of_lt_of_le Cardinal.one_lt_aleph0 (not_lt.mp h)
