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
two strictly nested closed invariant subspaces `0 < V < W < H`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V W : Submodule ℂ H,
        IsClosed (V : Set H) ∧ IsClosed (W : Set H) ∧
        ⊥ < V ∧ V < W ∧ W < ⊤ ∧
        (∀ x ∈ V, T x ∈ V) ∧ (∀ x ∈ W, T x ∈ W)

-- @@ Proof
theorem sep_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] (K : Submodule ℂ H) :
    TopologicalSpace.SeparableSpace K := by
  first
    | exact (TopologicalSpace.IsSeparable.mono
        (TopologicalSpace.isSeparable_univ_iff.2 ‹_›)
        (Set.subset_univ (K : Set H))).separableSpace
    | (haveI : TopologicalSpace.SecondCountableTopology H :=
          UniformSpace.secondCountable_of_separable H
       infer_instance)
    | (haveI : TopologicalSpace.SecondCountableTopology H :=
          EMetric.secondCountable_of_separable H
       infer_instance)
    | infer_instance

theorem down (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (S : H →L[ℂ] H) (K : Submodule ℂ H) (hKc : IsClosed (K : Set H))
    (hKi : ¬ FiniteDimensional ℂ K) (hKS : ∀ x ∈ K, S x ∈ K) :
    ∃ W : Submodule ℂ H, IsClosed (W : Set H) ∧ ⊥ < W ∧ W < K ∧ ∀ x ∈ W, S x ∈ W := by
  unfold Hypothesis at hyp
  haveI : CompleteSpace K := by
    first
      | exact hKc.completeSpace_coe
      | exact completeSpace_coe_iff_isComplete.2 hKc.isComplete
  haveI : TopologicalSpace.SeparableSpace K := sep_sub K
  let S' : K →L[ℂ] K := (S.comp K.subtypeL).codRestrict K (fun x => by
    first
      | exact hKS x x.2
      | simpa using hKS x x.2)
  obtain ⟨V, hVc, hVb, hVt, hVS⟩ := hyp (↥K) hKi S'
  refine ⟨V.map K.subtype, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_coe]
    first
      | exact hKc.isClosedMap_subtype_val _ hVc
      | exact IsClosed.trans (s := (K : Set H)) hVc hKc
      | exact (Topology.IsClosedEmbedding.subtypeVal hKc).isClosedMap _ hVc
      | exact (IsClosedEmbedding.subtypeVal hKc).isClosedMap _ hVc
      | exact (closedEmbedding_subtype_val hKc).isClosedMap _ hVc
      | (obtain ⟨t, ht, hts⟩ := isClosed_induced_iff.1 hVc
         have hEq : (⇑K.subtype '' (V : Set K)) = t ∩ (K : Set H) := by
           ext x
           constructor
           · rintro ⟨y, hy, rfl⟩
             refine ⟨?_, y.2⟩
             rw [← hts] at hy
             exact hy
           · rintro ⟨hxt, hxK⟩
             refine ⟨⟨x, hxK⟩, ?_, rfl⟩
             rw [← hts]
             exact hxt
         rw [hEq]
         exact ht.inter hKc)
  · rw [bot_lt_iff_ne_bot]
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).1 hVb
    intro hW
    have hmem : (v : H) ∈ V.map K.subtype := Submodule.mem_map.2 ⟨v, hv, rfl⟩
    rw [hW, Submodule.mem_bot] at hmem
    first
      | exact hv0 ((Submodule.coe_eq_zero).1 hmem)
      | exact hv0 (by exact_mod_cast hmem)
      | simp_all
  · refine lt_of_le_of_ne (Submodule.map_subtype_le K V) ?_
    intro hW
    apply hVt
    rw [eq_top_iff]
    intro k _
    have hk : (k : H) ∈ V.map K.subtype := by
      rw [hW]
      exact k.2
    obtain ⟨v, hv, hvk⟩ := Submodule.mem_map.1 hk
    have hvk' : v = k := by
      first
        | exact Subtype.ext hvk
        | (apply Subtype.ext; simpa using hvk)
    rw [← hvk']
    exact hv
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    first
      | exact Submodule.mem_map.2 ⟨S' v, hVS v hv, rfl⟩
      | exact Submodule.mem_map.2 ⟨S' v, hVS v hv, by simp [S']⟩

theorem main : Hypothesis → Result := by
  intro hyp
  have hyp' := hyp
  unfold Hypothesis at hyp'
  unfold Result
  intro H _ _ _ _ hfin T
  obtain ⟨V, hVc, hVb, hVt, hVT⟩ := hyp' H hfin T
  by_cases hVf : FiniteDimensional ℂ V
  · haveI := hVf
    haveI : CompleteSpace V := by
      first
        | exact hVc.completeSpace_coe
        | infer_instance
    have hVoc : IsClosed ((V.orthogonal : Submodule ℂ H) : Set H) :=
      Submodule.isClosed_orthogonal V
    have hVoS : ∀ x ∈ V.orthogonal, (ContinuousLinearMap.adjoint T) x ∈ V.orthogonal := by
      intro x hx
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact Submodule.inner_right_of_mem_orthogonal (hVT v hv) hx
    have hVoi : ¬ FiniteDimensional ℂ V.orthogonal := by
      intro hVo
      haveI := hVo
      apply hfin
      have hsup : V ⊔ V.orthogonal = ⊤ := by
        first
          | exact Submodule.sup_orthogonal_of_completeSpace
          | exact (Submodule.isCompl_orthogonal_of_completeSpace).sup_eq_top
          | exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
          | exact (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection).sup_eq_top
      haveI : FiniteDimensional ℂ (V ⊔ V.orthogonal : Submodule ℂ H) := by
        first
          | exact Submodule.finiteDimensional_sup V V.orthogonal
          | infer_instance
      haveI : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := by
        rw [← hsup]
        infer_instance
      first
        | exact Module.Finite.equiv (Submodule.topEquiv)
        | exact LinearEquiv.finiteDimensional (Submodule.topEquiv)
    obtain ⟨U, hUc, hUb, hUlt, hUS⟩ :=
      down hyp (ContinuousLinearMap.adjoint T) V.orthogonal hVoc hVoi hVoS
    haveI : CompleteSpace U := by
      first
        | exact hUc.completeSpace_coe
        | exact completeSpace_coe_iff_isComplete.2 hUc.isComplete
    refine ⟨V, U.orthogonal, hVc, Submodule.isClosed_orthogonal U,
      bot_lt_iff_ne_bot.2 hVb, ?_, ?_, hVT, ?_⟩
    · refine lt_of_le_of_ne
        (le_trans (Submodule.le_orthogonal_orthogonal V) (Submodule.orthogonal_le hUlt.le)) ?_
      intro h
      apply hUlt.ne
      rw [h, Submodule.orthogonal_orthogonal]
    · rw [lt_top_iff_ne_top]
      intro h
      apply hUb.ne'
      first
        | exact Submodule.orthogonal_eq_top_iff.1 h
        | (rw [← Submodule.orthogonal_orthogonal U, h]
           exact Submodule.top_orthogonal_eq_bot)
    · intro x hx
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact Submodule.inner_right_of_mem_orthogonal (hUS u hu) hx
  · obtain ⟨W, hWc, hWb, hWlt, hWT⟩ := down hyp T V hVc hVf hVT
    exact ⟨W, V, hWc, hVc, hWb, hWlt, lt_top_iff_ne_top.2 hVt, hWT, hVT⟩
