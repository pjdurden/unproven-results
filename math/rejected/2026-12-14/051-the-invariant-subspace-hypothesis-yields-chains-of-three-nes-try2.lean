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
has a chain `0 < W < V < H` of closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ W V : Submodule ℂ H,
        IsClosed (W : Set H) ∧ IsClosed (V : Set H) ∧
        ⊥ < W ∧ W < V ∧ V < ⊤ ∧
        (∀ x ∈ W, T x ∈ W) ∧ (∀ x ∈ V, T x ∈ V)

-- @@ Proof
theorem adj_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) (K : Submodule ℂ H) (hS : ∀ x ∈ K, S x ∈ K) :
    ∀ x ∈ Kᗮ, (ContinuousLinearMap.adjoint S) x ∈ Kᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact Submodule.inner_right_of_mem_orthogonal (hS u hu) hx

theorem descend (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (S : H →L[ℂ] H) (K : Submodule ℂ H) (hKc : IsClosed (K : Set H))
    (hK : ¬ FiniteDimensional ℂ K) (hS : ∀ x ∈ K, S x ∈ K) :
    ∃ W : Submodule ℂ H, IsClosed (W : Set H) ∧ W ≠ ⊥ ∧ W < K ∧ ∀ x ∈ W, S x ∈ W := by
  haveI : CompleteSpace K := by
    first
    | exact hKc.completeSpace_coe
    | exact IsClosed.completeSpace_coe hKc
  haveI : TopologicalSpace.SeparableSpace K := by
    first
    | infer_instance
    | exact TopologicalSpace.Subtype.separableSpace (K : Set H)
    | exact (TopologicalSpace.IsSeparable.of_separableSpace (K : Set H)).separableSpace
    | exact (TopologicalSpace.isSeparable_of_separableSpace (K : Set H)).separableSpace
    | (haveI : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
       infer_instance)
  let S' : K →L[ℂ] K := (S.comp K.subtypeL).codRestrict K (fun x => hS _ x.2)
  obtain ⟨W', hW'c, hW'bot, hW'top, hW'inv⟩ := hyp (↥K) hK S'
  refine ⟨W'.map K.subtype, ?_, ?_, ?_, ?_⟩
  · first
    | (rw [Submodule.map_coe]
       exact hKc.isClosedEmbedding_subtypeVal.isClosedMap _ hW'c)
    | (simp only [Submodule.map_coe, Submodule.coe_subtype]
       exact hKc.isClosedEmbedding_subtypeVal.isClosedMap _ hW'c)
    | (rw [Submodule.map_coe]
       exact hKc.closedEmbedding_subtype_val.isClosedMap _ hW'c)
    | (rw [Submodule.map_coe]
       exact K.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _ hW'c)
  · obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hW'bot
    rw [Submodule.ne_bot_iff]
    refine ⟨(w : H), Submodule.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
    intro h
    apply hw0
    first
    | exact Subtype.ext h
    | exact_mod_cast h
    | simpa using h
  · refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Submodule.mem_map.1 hx
      exact y.2
    · intro heq
      apply hW'top
      rw [eq_top_iff]
      intro k _
      have hk : (k : H) ∈ W'.map K.subtype := by
        rw [heq]
        exact k.2
      obtain ⟨k', hk', hkk⟩ := Submodule.mem_map.1 hk
      have hkk' : k' = k := Subtype.ext hkk
      rw [← hkk']
      exact hk'
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_map.2 ⟨S' w, hW'inv w hw, rfl⟩

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ hH T
  obtain ⟨V, hVc, hVbot, hVtop, hVinv⟩ := hyp H hH T
  haveI : CompleteSpace V := by
    first
    | exact hVc.completeSpace_coe
    | exact IsClosed.completeSpace_coe hVc
  by_cases hVf : FiniteDimensional ℂ V
  · have hOf : ¬ FiniteDimensional ℂ Vᗮ := by
      intro h2
      apply hH
      haveI := hVf
      haveI := h2
      have htop : V ⊔ Vᗮ = ⊤ := by
        first
        | exact Submodule.sup_orthogonal_of_completeSpace
        | exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
        | simp
      have h3 : FiniteDimensional ℂ ↥(V ⊔ Vᗮ) := inferInstance
      rw [htop] at h3
      haveI := h3
      first
      | exact LinearEquiv.finiteDimensional Submodule.topEquiv
      | exact Module.Finite.equiv Submodule.topEquiv
    have hVoc : IsClosed ((Vᗮ : Submodule ℂ H) : Set H) := by
      first
      | exact Submodule.isClosed_orthogonal V
      | exact Submodule.isClosed_orthogonal (K := V)
      | exact V.isClosed_orthogonal
    obtain ⟨U, hUc, hUbot, hUlt, hUinv⟩ :=
      descend hyp (ContinuousLinearMap.adjoint T) Vᗮ hVoc hOf (adj_inv T V hVinv)
    haveI : CompleteSpace U := by
      first
      | exact hUc.completeSpace_coe
      | exact IsClosed.completeSpace_coe hUc
    have hTU : ∀ x ∈ Uᗮ, T x ∈ Uᗮ := by
      have h := adj_inv (ContinuousLinearMap.adjoint T) U hUinv
      simpa only [ContinuousLinearMap.adjoint_adjoint] using h
    have hUoo : Uᗮᗮ = U := by
      first
      | exact Submodule.orthogonal_orthogonal U
      | exact Submodule.orthogonal_orthogonal (K := U)
      | exact U.orthogonal_orthogonal
    have hUoc : IsClosed ((Uᗮ : Submodule ℂ H) : Set H) := by
      first
      | exact Submodule.isClosed_orthogonal U
      | exact Submodule.isClosed_orthogonal (K := U)
      | exact U.isClosed_orthogonal
    refine ⟨V, Uᗮ, hVc, hUoc, bot_lt_iff_ne_bot.2 hVbot, ?_, ?_, hVinv, hTU⟩
    · refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        rw [Submodule.mem_orthogonal]
        intro u hu
        exact Submodule.inner_left_of_mem_orthogonal hx (hUlt.le hu)
      · intro h
        apply hUlt.ne
        rw [← hUoo, ← h]
    · rw [lt_top_iff_ne_top]
      intro h
      apply hUbot
      rw [← hUoo, h]
      first
      | exact Submodule.top_orthogonal_eq_bot
      | simp
  · obtain ⟨W, hWc, hWbot, hWlt, hWinv⟩ := descend hyp T V hVc hVf hVinv
    exact ⟨W, V, hWc, hVc, bot_lt_iff_ne_bot.2 hWbot, hWlt,
      lt_top_iff_ne_top.2 hVtop, hWinv, hVinv⟩

theorem reverse : Result → Hypothesis := by
  intro hR H _ _ _ _ hH T
  obtain ⟨W, V, _, hVc, hW, hWV, hV, _, hVi⟩ := hR H hH T
  exact ⟨V, hVc, (lt_trans hW hWV).ne', hV.ne, hVi⟩
