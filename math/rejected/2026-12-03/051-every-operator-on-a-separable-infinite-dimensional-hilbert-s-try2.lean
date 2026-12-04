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
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space has
a strict two-step chain `{0} ≠ V < W ≠ H` of closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V W : Submodule ℂ H,
        IsClosed (V : Set H) ∧ IsClosed (W : Set H) ∧ V ≠ ⊥ ∧ V < W ∧ W ≠ ⊤ ∧
        (∀ x ∈ V, T x ∈ V) ∧ (∀ x ∈ W, T x ∈ W)

-- @@ Proof
theorem restrict_step (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (hinf : ¬ FiniteDimensional ℂ K)
    (S : H →L[ℂ] H) (hS : ∀ x ∈ K, S x ∈ K) :
    ∃ U : Submodule ℂ H, IsClosed (U : Set H) ∧ U ≠ ⊥ ∧ U < K ∧ ∀ x ∈ U, S x ∈ U := by
  haveI : CompleteSpace K := hK.completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace K := by
    first
    | exact inferInstance
    | exact (TopologicalSpace.isSeparable_of_separableSpace (K : Set H)).separableSpace
    | exact (TopologicalSpace.IsSeparable.of_separableSpace (K : Set H)).separableSpace
    | (haveI : TopologicalSpace.SecondCountableTopology H :=
          UniformSpace.secondCountable_of_separable H
       exact inferInstance)
    | (haveI : TopologicalSpace.SecondCountableTopology H :=
          EMetric.secondCountable_of_separable H
       exact inferInstance)
  let S' : K →L[ℂ] K := (S.comp K.subtypeL).codRestrict K (fun x => hS _ x.2)
  obtain ⟨V, hVc, hVb, hVt, hVi⟩ := hyp K hinf S'
  refine ⟨V.map K.subtype, ?_, ?_, ?_, ?_⟩
  · have he : ((V.map K.subtype : Submodule ℂ H) : Set H) = Subtype.val '' (V : Set K) := by
      first
      | rfl
      | simp [Submodule.map_coe]
    rw [he]
    exact hK.isClosedMap_subtype_val _ hVc
  · rw [Submodule.ne_bot_iff] at hVb ⊢
    obtain ⟨x, hx, hx0⟩ := hVb
    exact ⟨(x : H), Submodule.mem_map_of_mem hx, fun h => hx0 (by simpa using h)⟩
  · refine lt_of_le_of_ne (Submodule.map_subtype_le K V) ?_
    intro h
    apply hVt
    rw [eq_top_iff]
    intro y _
    have hy : (y : H) ∈ V.map K.subtype := by rw [h]; exact y.2
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.1 hy
    have hzy' : z = y := Subtype.ext hzy
    rw [← hzy']
    exact hz
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_map.2 ⟨S' z, hVi z hz, rfl⟩

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ hH T
  obtain ⟨V, hVc, hVb, hVt, hVi⟩ := hyp H hH T
  by_cases hfin : FiniteDimensional ℂ V
  · haveI : CompleteSpace V := hVc.completeSpace_coe
    have hOc : IsClosed (V.orthogonal : Set H) := Submodule.isClosed_orthogonal V
    have hOinf : ¬ FiniteDimensional ℂ V.orthogonal := by
      intro hO
      apply hH
      haveI := hfin
      haveI := hO
      have hsup : V ⊔ V.orthogonal = ⊤ := by
        first
        | exact Submodule.sup_orthogonal_of_completeSpace
        | exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
        | exact (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection).sup_eq_top
      haveI : FiniteDimensional ℂ ↥(V ⊔ V.orthogonal) := inferInstance
      haveI : FiniteDimensional ℂ ↥(⊤ : Submodule ℂ H) := by
        rw [← hsup]
        infer_instance
      first
      | exact LinearEquiv.finiteDimensional Submodule.topEquiv
      | exact Module.Finite.equiv Submodule.topEquiv
    have hOinv : ∀ x ∈ V.orthogonal, ContinuousLinearMap.adjoint T x ∈ V.orthogonal := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hx _ (hVi u hu)
    obtain ⟨U, hUc, hUb, hUlt, hUi⟩ :=
      restrict_step hyp V.orthogonal hOc hOinf (ContinuousLinearMap.adjoint T) hOinv
    haveI : CompleteSpace U := hUc.completeSpace_coe
    have h2 : U.orthogonal.orthogonal = U := by
      first
      | exact Submodule.orthogonal_orthogonal U
      | exact Submodule.orthogonal_orthogonal
    refine ⟨V, U.orthogonal, hVc, Submodule.isClosed_orthogonal U, hVb, ?_, ?_, hVi, ?_⟩
    · refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        rw [Submodule.mem_orthogonal]
        intro u hu
        exact Submodule.inner_left_of_mem_orthogonal hx (hUlt.le hu)
      · intro h
        apply hUlt.ne
        rw [h, h2]
    · intro h
      apply hUb
      rw [← h2, h, Submodule.top_orthogonal_eq_bot]
    · intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hx _ (hUi u hu)
  · obtain ⟨U, hUc, hUb, hUlt, hUi⟩ := restrict_step hyp V hVc hfin T hVi
    exact ⟨U, V, hUc, hVc, hUb, hUlt, hVt, hUi, hVi⟩

theorem reverse : Result → Hypothesis := by
  intro hR H _ _ _ _ hH T
  obtain ⟨V, W, hVc, _, hVb, hVW, _, hVi, _⟩ := hR H hH T
  exact ⟨V, hVc, hVb, ne_top_of_lt hVW, hVi⟩
