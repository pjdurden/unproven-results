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
admits a strictly nested pair of nontrivial closed invariant subspaces
`0 < V < W < H`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V W : Submodule ℂ H,
        IsClosed (V : Set H) ∧ IsClosed (W : Set H) ∧ ⊥ < V ∧ V < W ∧ W < ⊤ ∧
        (∀ x ∈ V, T x ∈ V) ∧ (∀ x ∈ W, T x ∈ W)

-- @@ Proof
theorem completeSpace_of_closed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : Submodule ℂ H) (hV : IsClosed (V : Set H)) : CompleteSpace V := by
  first
  | exact hV.completeSpace_coe
  | exact completeSpace_coe_iff_isComplete.2 hV.isComplete

theorem separable_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] (V : Submodule ℂ H) :
    TopologicalSpace.SeparableSpace V := by
  first
  | exact inferInstance
  | exact (TopologicalSpace.isSeparable_of_separableSpace (V : Set H)).separableSpace
  | exact ((TopologicalSpace.isSeparable_univ_iff.2 ‹_›).mono (Set.subset_univ _)).separableSpace

theorem shrink (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) (hVc : IsClosed (V : Set H))
    (hinf : ¬ FiniteDimensional ℂ V) (hT : ∀ x ∈ V, T x ∈ V) :
    ∃ W : Submodule ℂ H, IsClosed (W : Set H) ∧ W ≠ ⊥ ∧ W < V ∧ ∀ x ∈ W, T x ∈ W := by
  haveI : CompleteSpace V := completeSpace_of_closed V hVc
  haveI : TopologicalSpace.SeparableSpace V := separable_sub V
  let S : V →L[ℂ] V := (T.comp V.subtypeL).codRestrict V (fun x => hT x x.2)
  obtain ⟨U, hUc, hU0, hUtop, hUinv⟩ := hyp (↥V) hinf S
  refine ⟨U.map V.subtype, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_coe]
    first
    | exact hVc.isClosedEmbedding_subtypeVal.isClosedMap _ hUc
    | exact hVc.closedEmbedding_subtype_val.isClosedMap _ hUc
  · intro h
    apply hU0
    rw [eq_bot_iff]
    intro x hx
    have hmem : (x : H) ∈ U.map V.subtype := Submodule.mem_map.2 ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    first
    | exact Subtype.ext hmem
    | exact Subtype.ext (by simpa using hmem)
  · refine lt_of_le_of_ne (Submodule.map_subtype_le V U) ?_
    intro h
    apply hUtop
    rw [eq_top_iff]
    intro x _
    have hmem : (x : H) ∈ U.map V.subtype := by rw [h]; exact x.2
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.1 hmem
    have hyx : y = x := Subtype.ext hxy
    rw [← hyx]
    exact hy
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_map.2 ⟨S y, hUinv y hy, rfl⟩

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ hinf T
  obtain ⟨V, hVc, hV0, hVtop, hVinv⟩ := hyp H hinf T
  by_cases hfin : FiniteDimensional ℂ V
  · haveI : CompleteSpace V := completeSpace_of_closed V hVc
    have hperp : ¬ FiniteDimensional ℂ Vᗮ := by
      intro hf
      apply hinf
      have h1 : V ⊔ Vᗮ = ⊤ := by
        first
        | exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
        | exact Submodule.sup_orthogonal_of_completeSpace
      have hfs : FiniteDimensional ℂ (V ⊔ Vᗮ : Submodule ℂ H) := inferInstance
      first
      | exact Module.Finite.equiv ((LinearEquiv.ofEq _ _ h1).trans Submodule.topEquiv)
      | exact LinearEquiv.finiteDimensional ((LinearEquiv.ofEq _ _ h1).trans Submodule.topEquiv)
    have hVpc : IsClosed ((Vᗮ : Submodule ℂ H) : Set H) := Submodule.isClosed_orthogonal V
    have hVpinv : ∀ x ∈ Vᗮ, (ContinuousLinearMap.adjoint T) x ∈ Vᗮ := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hx _ (hVinv u hu)
    obtain ⟨U, hUc, hU0, hUlt, hUinv⟩ :=
      shrink hyp (ContinuousLinearMap.adjoint T) Vᗮ hVpc hperp hVpinv
    haveI : CompleteSpace U := completeSpace_of_closed U hUc
    refine ⟨V, Uᗮ, hVc, Submodule.isClosed_orthogonal U, bot_lt_iff_ne_bot.2 hV0,
      ?_, ?_, hVinv, ?_⟩
    · refine lt_of_le_of_ne ?_ ?_
      · exact (Submodule.le_orthogonal_orthogonal V).trans (Submodule.orthogonal_le hUlt.le)
      · intro h
        apply hUlt.ne
        rw [h, Submodule.orthogonal_orthogonal]
    · rw [lt_top_iff_ne_top]
      intro h
      apply hU0
      rw [eq_bot_iff]
      calc U ≤ Uᗮᗮ := Submodule.le_orthogonal_orthogonal U
        _ = ⊥ := by rw [h, Submodule.top_orthogonal_eq_bot]
    · intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hx _ (hUinv u hu)
  · obtain ⟨W, hWc, hW0, hWlt, hWinv⟩ := shrink hyp T V hVc hfin hVinv
    exact ⟨W, V, hWc, hVc, bot_lt_iff_ne_bot.2 hW0, hWlt, lt_top_iff_ne_top.2 hVtop,
      hWinv, hVinv⟩

theorem reverse : Result → Hypothesis := by
  intro hres H _ _ _ _ hinf T
  obtain ⟨V, W, _, hWc, hV, hVW, hWtop, _, hWinv⟩ := hres H hinf T
  exact ⟨W, hWc, (lt_trans hV hVW).ne', hWtop.ne, hWinv⟩
