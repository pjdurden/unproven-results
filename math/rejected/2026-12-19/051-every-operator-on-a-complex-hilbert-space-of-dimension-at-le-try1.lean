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
/-- Every bounded operator on a complex Hilbert space of dimension at least 2
(not spanned by a single vector), of arbitrary dimension and density character,
has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (∀ v : H, Submodule.span ℂ {v} ≠ ⊤) →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

-- @@ Proof
open TopologicalSpace

lemma nontrivial_of_not_span_top {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h2 : ∀ v : H, Submodule.span ℂ {v} ≠ ⊤) : Nontrivial H := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  apply h2 0
  ext z
  simp [Subsingleton.elim z 0]

lemma fin_case (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (h2 : ∀ v : H, Submodule.span ℂ {v} ≠ ⊤) (T : H →L[ℂ] H) :
    ∃ V : Submodule ℂ H, IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  haveI : Nontrivial H := nontrivial_of_not_span_top h2
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T : Module.End ℂ H)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : T v = μ • v := hv.apply_eq_smul
  have hc : IsClosed ((Submodule.span ℂ {v} : Submodule ℂ H) : Set H) := by
    first
    | exact Submodule.closed_of_finiteDimensional _
    | exact Submodule.isClosed_of_finiteDimensional _
    | exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed
    | (rw [← Submodule.orthogonal_orthogonal (Submodule.span ℂ {v})]
       exact Submodule.isClosed_orthogonal _)
  refine ⟨Submodule.span ℂ {v}, hc, ?_, h2 v, ?_⟩
  · intro h
    exact hv.2 (Submodule.span_singleton_eq_bot.1 h)
  · intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hTv, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

lemma orbit_case {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) (hx : x ≠ 0) :
    (∃ V : Submodule ℂ H, IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ y ∈ V, T y ∈ V) ∨
      SeparableSpace H := by
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule ℂ H,
      S = Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) := ⟨_, rfl⟩
  have hS : ∀ y ∈ S, T y ∈ S := by
    have hle : S ≤ S.comap (T : H →ₗ[ℂ] H) := by
      rw [hSdef, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      apply Submodule.subset_span
      refine ⟨n + 1, ?_⟩
      first
      | (show (T ^ (n + 1)) x = T ((T ^ n) x)
         rw [pow_succ', ContinuousLinearMap.mul_apply])
      | simp [pow_succ']
      | rfl
    intro y hy
    exact Submodule.mem_comap.1 (hle hy)
  have hxS : x ∈ S := by
    rw [hSdef]
    exact Submodule.subset_span ⟨0, by simp⟩
  have hW : ∀ y ∈ S.topologicalClosure, T y ∈ S.topologicalClosure := by
    intro y hy
    have h1 : y ∈ closure (S : Set H) := by
      rw [← Submodule.topologicalClosure_coe]; exact hy
    have h3 : T '' (S : Set H) ⊆ (S : Set H) := by
      rintro _ ⟨z, hz, rfl⟩; exact hS z hz
    have h2 : T y ∈ closure (T '' (S : Set H)) :=
      image_closure_subset_closure_image T.continuous ⟨y, h1, rfl⟩
    have h4 : T y ∈ closure (S : Set H) := closure_mono h3 h2
    rw [← Submodule.topologicalClosure_coe] at h4
    exact h4
  by_cases htop : S.topologicalClosure = ⊤
  · right
    have hr : IsSeparable (Set.range fun n : ℕ => (T ^ n) x) := by
      first
      | exact (Set.countable_range _).isSeparable
      | exact ⟨_, Set.countable_range _, subset_closure⟩
      | (show ∃ c : Set H, c.Countable ∧ (Set.range fun n : ℕ => (T ^ n) x) ⊆ closure c
         exact ⟨_, Set.countable_range _, subset_closure⟩)
    have hsepS : IsSeparable (S : Set H) := by
      rw [hSdef]
      exact IsSeparable.span hr
    have hcl : IsSeparable (closure (S : Set H)) := by
      first
      | exact hsepS.closure
      | (obtain ⟨c, hc, hSc⟩ := hsepS
         exact ⟨c, hc, closure_minimal hSc isClosed_closure⟩)
      | (obtain ⟨c, hc, hSc⟩ := hsepS
         show ∃ c : Set H, c.Countable ∧ closure (S : Set H) ⊆ closure c
         exact ⟨c, hc, closure_minimal hSc isClosed_closure⟩)
    have huniv : (S.topologicalClosure : Set H) = Set.univ := by
      rw [htop, Submodule.top_coe]
    rw [Submodule.topologicalClosure_coe] at huniv
    rw [huniv] at hcl
    exact isSeparable_univ_iff.1 hcl
  · left
    refine ⟨S.topologicalClosure, Submodule.isClosed_topologicalClosure S, ?_, htop, hW⟩
    intro hbot
    have hmem : x ∈ S.topologicalClosure := Submodule.le_topologicalClosure S hxS
    rw [hbot] at hmem
    exact hx ((Submodule.mem_bot ℂ).1 hmem)

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ h2 T
  haveI : Nontrivial H := nontrivial_of_not_span_top h2
  by_cases hfin : FiniteDimensional ℂ H
  · haveI := hfin
    exact fin_case H h2 T
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    rcases orbit_case T x hx with h | h
    · exact h
    · haveI := h
      exact hyp H hfin T

theorem reverse : Result → Hypothesis := by
  intro hR H _ _ _ _ hfin T
  refine hR H (fun v hv => hfin ?_) T
  first
  | exact ⟨⟨{v}, by simpa using hv⟩⟩
  | exact Module.finite_def.2 ⟨{v}, by simpa using hv⟩
