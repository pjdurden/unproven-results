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
open scoped InnerProductSpace

/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
has two nested closed invariant subspaces `⊥ < V < W < ⊤`. -/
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
open scoped InnerProductSpace

lemma sep_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] (V : Submodule ℂ H) :
    TopologicalSpace.SeparableSpace V := by
  exact inferInstance

lemma inner_step {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hyp : Hypothesis) (S : H →L[ℂ] H)
    (V : Submodule ℂ H) (hVc : IsClosed (V : Set H)) (hVinf : ¬ FiniteDimensional ℂ V)
    (hVi : ∀ x ∈ V, S x ∈ V) :
    ∃ W : Submodule ℂ H, IsClosed (W : Set H) ∧ W ≠ ⊥ ∧ W ≤ V ∧ W ≠ V ∧
      ∀ x ∈ W, S x ∈ W := by
  haveI : CompleteSpace V := hVc.completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace V := sep_sub V
  let R : V →L[ℂ] V := (S.comp V.subtypeL).codRestrict V (fun x => hVi x x.2)
  obtain ⟨W', hW'c, hW'b, hW't, hW'i⟩ := hyp (↥V) hVinf R
  refine ⟨W'.map V.subtype, ?_, ?_, Submodule.map_subtype_le V W', ?_, ?_⟩
  · first
    | (rw [Submodule.map_coe]; exact hVc.isClosedMap_subtype_val _ hW'c)
    | exact hVc.isClosedEmbedding_subtypeVal.isClosedMap _ hW'c
    | exact (hVc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hW'c
  · intro h
    apply hW'b
    rw [← Submodule.map_bot V.subtype] at h
    exact Submodule.map_injective_of_injective V.injective_subtype h
  · intro h
    apply hW't
    exact Submodule.map_injective_of_injective V.injective_subtype
      (h.trans (Submodule.map_subtype_top V).symm)
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨R y, hW'i y hy, rfl⟩

lemma outer_step {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hyp : Hypothesis) (T : H →L[ℂ] H)
    (V : Submodule ℂ H) (hVc : IsClosed (V : Set H)) (hVinf : ¬ FiniteDimensional ℂ Vᗮ)
    (hVi : ∀ x ∈ V, T x ∈ V) :
    ∃ U : Submodule ℂ H, IsClosed (U : Set H) ∧ V ≤ U ∧ V ≠ U ∧ U ≠ ⊤ ∧
      ∀ x ∈ U, T x ∈ U := by
  have hadj : ∀ x ∈ Vᗮ, (ContinuousLinearMap.adjoint T) x ∈ Vᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hx _ (hVi u hu)
  obtain ⟨W, hWc, hWb, hWle, hWne, hWi⟩ :=
    inner_step hyp (ContinuousLinearMap.adjoint T) Vᗮ (Submodule.isClosed_orthogonal V)
      hVinf hadj
  haveI : CompleteSpace W := hWc.completeSpace_coe
  haveI : CompleteSpace V := hVc.completeSpace_coe
  refine ⟨Wᗮ, Submodule.isClosed_orthogonal W, ?_, ?_, ?_, ?_⟩
  · exact (Submodule.le_orthogonal_orthogonal V).trans (Submodule.orthogonal_le hWle)
  · intro h
    apply hWne
    rw [h, Submodule.orthogonal_orthogonal]
  · intro h
    apply hWb
    first
    | exact Submodule.orthogonal_eq_top_iff.mp h
    | rw [← Submodule.orthogonal_orthogonal W, h, Submodule.top_orthogonal_eq_bot]
  · intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro w hw
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hx _ (hWi w hw)

theorem main : Hypothesis → Result := by
  intro hyp H i1 i2 i3 i4 hH T
  obtain ⟨V, hVc, hVb, hVt, hVi⟩ := hyp H hH T
  haveI : CompleteSpace V := hVc.completeSpace_coe
  by_cases hfin : FiniteDimensional ℂ V
  · have hperp : ¬ FiniteDimensional ℂ Vᗮ := by
      intro hp
      apply hH
      have hsup : V ⊔ Vᗮ = ⊤ := by
        first
        | exact Submodule.sup_orthogonal_of_completeSpace
        | exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
      have hfd : FiniteDimensional ℂ ↥(V ⊔ Vᗮ) := inferInstance
      rw [hsup] at hfd
      first
      | exact (Submodule.topEquiv : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] H).finiteDimensional
      | exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] H)
    obtain ⟨U, hUc, hVU, hVU', hUt, hUi⟩ := outer_step hyp T V hVc hperp hVi
    exact ⟨V, U, hVc, hUc, bot_lt_iff_ne_bot.mpr hVb, lt_of_le_of_ne hVU hVU',
      lt_top_iff_ne_top.mpr hUt, hVi, hUi⟩
  · obtain ⟨W, hWc, hWb, hWV, hWV', hWi⟩ := inner_step hyp T V hVc hfin hVi
    exact ⟨W, V, hWc, hVc, bot_lt_iff_ne_bot.mpr hWb, lt_of_le_of_ne hWV hWV',
      lt_top_iff_ne_top.mpr hVt, hWi, hVi⟩
