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
admits a chain `0 < V₁ < V₂ < H` of closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V₁ V₂ : Submodule ℂ H,
        IsClosed (V₁ : Set H) ∧ IsClosed (V₂ : Set H) ∧
        V₁ ≠ ⊥ ∧ V₁ < V₂ ∧ V₂ ≠ ⊤ ∧
        (∀ x ∈ V₁, T x ∈ V₁) ∧ (∀ x ∈ V₂, T x ∈ V₂)

-- @@ Proof
theorem sub_step (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (K : Submodule ℂ H) (hKc : IsClosed (K : Set H)) (hKinf : ¬ FiniteDimensional ℂ K)
    (S : H →L[ℂ] H) (hS : ∀ x ∈ K, S x ∈ K) :
    ∃ U : Submodule ℂ H, IsClosed (U : Set H) ∧ U ≠ ⊥ ∧ U < K ∧ ∀ x ∈ U, S x ∈ U := by
  haveI : CompleteSpace K := hKc.completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace K :=
    ((TopologicalSpace.isSeparable_univ_iff.mpr ‹TopologicalSpace.SeparableSpace H›).mono
      (Set.subset_univ (K : Set H))).separableSpace
  let R : K →L[ℂ] K := (S.comp K.subtypeL).codRestrict K (fun x => hS x x.2)
  obtain ⟨W, hWc, hWb, hWt, hWi⟩ := hyp K hKinf R
  have hinj : Function.Injective (Submodule.map K.subtype : Submodule ℂ K → Submodule ℂ H) :=
    Submodule.map_injective_of_injective (f := K.subtype) Subtype.coe_injective
  refine ⟨W.map K.subtype, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_coe]
    exact hKc.isClosedMap_subtype_val _ hWc
  · intro h
    apply hWb
    apply hinj
    rw [h, Submodule.map_bot]
  · refine lt_of_le_of_ne (Submodule.map_subtype_le K W) ?_
    intro h
    apply hWt
    apply hinj
    rw [h, Submodule.map_subtype_top]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨R y, hWi y hy, rfl⟩

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ hinf T
  obtain ⟨V, hVc, hVb, hVt, hVi⟩ := hyp H hinf T
  haveI : CompleteSpace V := hVc.completeSpace_coe
  by_cases hV : FiniteDimensional ℂ V
  · have hVo : ¬ FiniteDimensional ℂ Vᗮ := by
      intro hVo
      apply hinf
      have htop : V ⊔ Vᗮ = ⊤ := by
        refine eq_top_iff.mpr (fun x _ => ?_)
        have hx : x = V.starProjection x + (x - V.starProjection x) := by abel
        rw [hx]
        exact Submodule.add_mem_sup (V.starProjection_apply_mem x)
          (Submodule.sub_starProjection_mem_orthogonal (K := V) x)
      have hfg : (V ⊔ Vᗮ).FG :=
        (Module.Finite.iff_fg.mp hV).sup (Module.Finite.iff_fg.mp hVo)
      rw [htop] at hfg
      exact Module.finite_def.mpr hfg
    have hT' : ∀ x ∈ Vᗮ, (ContinuousLinearMap.adjoint T) x ∈ Vᗮ := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hx (T u) (hVi u hu)
    obtain ⟨W, hWc, hWb, hWlt, hWi⟩ :=
      sub_step hyp Vᗮ (Submodule.isClosed_orthogonal V) hVo _ hT'
    haveI : CompleteSpace W := hWc.completeSpace_coe
    refine ⟨V, Wᗮ, hVc, Submodule.isClosed_orthogonal W, hVb, ?_, ?_, hVi, ?_⟩
    · refine lt_of_le_of_ne ?_ ?_
      · exact (Submodule.le_orthogonal_orthogonal V).trans (Submodule.orthogonal_le hWlt.le)
      · intro h
        apply hWlt.ne
        have := Submodule.orthogonal_orthogonal (K := W)
        rw [← h] at this
        exact this.symm
    · intro h
      apply hWb
      have := Submodule.orthogonal_orthogonal (K := W)
      rw [h, Submodule.top_orthogonal_eq_bot] at this
      exact this.symm
    · intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro w hw
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hx _ (hWi w hw)
  · obtain ⟨U, hUc, hUb, hUlt, hUi⟩ := sub_step hyp V hVc hV T hVi
    exact ⟨U, V, hUc, hVc, hUb, hUlt, hVt, hUi, hVi⟩
