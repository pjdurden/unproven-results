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
admits a strict flag `0 < V₁ < V₂ < ⊤` of closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V₁ V₂ : Submodule ℂ H,
        IsClosed (V₁ : Set H) ∧ IsClosed (V₂ : Set H) ∧
        ⊥ < V₁ ∧ V₁ < V₂ ∧ V₂ < ⊤ ∧
        (∀ x ∈ V₁, T x ∈ V₁) ∧ (∀ x ∈ V₂, T x ∈ V₂)

-- @@ Proof
theorem sub_step (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (S : H →L[ℂ] H) (V : Submodule ℂ H) (hVc : IsClosed (V : Set H))
    (hVi : ∀ x ∈ V, S x ∈ V) (hVinf : ¬ FiniteDimensional ℂ V) :
    ∃ W : Submodule ℂ H, IsClosed (W : Set H) ∧ W ≠ ⊥ ∧ W < V ∧
      ∀ x ∈ W, S x ∈ W := by
  unfold Hypothesis at hyp
  haveI : CompleteSpace V := hVc.completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace V := by
    first
    | infer_instance
    | exact (TopologicalSpace.isSeparable_of_separableSpace (V : Set H)).separableSpace
    | exact TopologicalSpace.IsSeparable.separableSpace
        (TopologicalSpace.isSeparable_of_separableSpace _)
    | (haveI : SecondCountableTopology H := EMetric.secondCountable_of_separable H
       infer_instance)
    | (haveI : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
       infer_instance)
  let R : V →L[ℂ] V := (S.comp V.subtypeL).codRestrict V (fun x => hVi x x.2)
  obtain ⟨W, hWc, hW0, hWt, hWi⟩ := hyp V hVinf R
  refine ⟨W.map V.subtype, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_coe]
    try simp only [Submodule.coe_subtype]
    first
    | exact hVc.isClosedMap_subtype_val _ hWc
    | exact (hVc.isClosedEmbedding_subtypeVal).isClosedMap _ hWc
    | exact (hVc.closedEmbedding_subtype_val).isClosedMap _ hWc
    | exact hWc.trans hVc
  · obtain ⟨w, hw, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      first
      | exact (Submodule.ne_bot_iff W).1 hW0
      | exact Submodule.exists_mem_ne_zero_of_ne_bot hW0
    rw [Submodule.ne_bot_iff]
    exact ⟨(w : H), Submodule.mem_map_of_mem hw,
      fun h => hw0 (Subtype.ext (by simpa using h))⟩
  · have hle : W.map V.subtype ≤ V := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := Submodule.mem_map.1 hx
      exact w.2
    refine lt_of_le_of_ne hle ?_
    intro hEq
    apply hWt
    rw [Submodule.eq_top_iff']
    intro v
    have hv : (v : H) ∈ W.map V.subtype := by
      rw [hEq]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 hv
    have hwv' : w = v := Subtype.ext hwv
    rw [← hwv']
    exact hw
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_map.2 ⟨R w, hWi w hw, rfl⟩

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro H _ _ _ _ hH T
  have hyp' := hyp
  unfold Hypothesis at hyp'
  obtain ⟨V, hVc, hV0, hVt, hVi⟩ := hyp' H hH T
  haveI : CompleteSpace V := hVc.completeSpace_coe
  by_cases hfin : FiniteDimensional ℂ V
  · have hperp : ¬ FiniteDimensional ℂ (Vᗮ) := by
      intro hf
      apply hH
      have hsup : V ⊔ Vᗮ = ⊤ := by
        first
        | exact Submodule.sup_orthogonal_of_completeSpace
        | exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
      have h1 : FiniteDimensional ℂ (↥(V ⊔ Vᗮ)) := inferInstance
      rw [hsup] at h1
      first
      | exact LinearEquiv.finiteDimensional (Submodule.topEquiv)
      | exact Module.finite_def.2 ((Submodule.fg_iff_finiteDimensional _).2 h1)
    have hTi : ∀ x ∈ Vᗮ, ContinuousLinearMap.adjoint T x ∈ Vᗮ := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hx _ (hVi u hu)
    have hVpc : IsClosed ((Vᗮ : Submodule ℂ H) : Set H) := by
      first
      | exact Submodule.isClosed_orthogonal V
      | exact Submodule.isClosed_orthogonal _
      | exact Submodule.isClosed_orthogonal
    obtain ⟨W, hWc, hW0, hWlt, hWi⟩ :=
      sub_step hyp (ContinuousLinearMap.adjoint T) Vᗮ hVpc hTi hperp
    haveI : CompleteSpace W := hWc.completeSpace_coe
    have hWpc : IsClosed ((Wᗮ : Submodule ℂ H) : Set H) := by
      first
      | exact Submodule.isClosed_orthogonal W
      | exact Submodule.isClosed_orthogonal _
      | exact Submodule.isClosed_orthogonal
    have hle : V ≤ Wᗮ := by
      intro v hv
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw' := hWlt.le hw
      rw [Submodule.mem_orthogonal'] at hw'
      exact hw' v hv
    refine ⟨V, Wᗮ, hVc, hWpc, bot_lt_iff_ne_bot.mpr hV0, ?_, ?_, hVi, ?_⟩
    · refine lt_of_le_of_ne hle ?_
      intro hEq
      apply hWlt.ne
      have h2 := Submodule.orthogonal_orthogonal (K := W)
      rw [← hEq] at h2
      exact h2.symm
    · rw [lt_top_iff_ne_top]
      intro hEq
      apply hW0
      have h2 := Submodule.orthogonal_orthogonal (K := W)
      rw [hEq, Submodule.top_orthogonal_eq_bot] at h2
      exact h2.symm
    · intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hx _ (hWi u hu)
  · obtain ⟨W, hWc, hW0, hWlt, hWi⟩ := sub_step hyp T V hVc hVi hfin
    exact ⟨W, V, hWc, hVc, bot_lt_iff_ne_bot.mpr hW0, hWlt,
      lt_top_iff_ne_top.mpr hVt, hWi, hVi⟩

theorem reverse : Result → Hypothesis := by
  intro h
  unfold Result at h
  unfold Hypothesis
  intro H _ _ _ _ hH T
  obtain ⟨V₁, V₂, h1, _, hb, h12, ht, hi1, _⟩ := h H hH T
  exact ⟨V₁, h1, bot_lt_iff_ne_bot.mp hb, (h12.trans ht).ne, hi1⟩
