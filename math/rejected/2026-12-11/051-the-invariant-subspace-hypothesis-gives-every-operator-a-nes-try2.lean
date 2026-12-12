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
two nested closed invariant subspaces `{0} < V < W < H`. -/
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
theorem sub_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hyp : Hypothesis) (S : H →L[ℂ] H)
    (U : Submodule ℂ H) (hU : IsClosed (U : Set H)) (hUinf : ¬ FiniteDimensional ℂ U)
    (hSU : ∀ x ∈ U, S x ∈ U) :
    ∃ W : Submodule ℂ H, IsClosed (W : Set H) ∧ W ≠ ⊥ ∧ W < U ∧ ∀ x ∈ W, S x ∈ W := by
  unfold Hypothesis at hyp
  haveI : CompleteSpace U := hU.completeSpace_coe
  let S' : U →L[ℂ] U := (S.comp U.subtypeL).codRestrict U (fun x => hSU x x.2)
  obtain ⟨V, hVc, hVb, hVt, hVi⟩ := hyp U hUinf S'
  refine ⟨V.map U.subtype, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_coe]
    exact hU.isClosedEmbedding_subtypeVal.isClosedMap _ hVc
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVb
    intro h
    have hmem : (v : H) ∈ V.map U.subtype := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hv0 ((Submodule.coe_eq_zero).mp hmem)
  · refine lt_of_le_of_ne (Submodule.map_subtype_le U V) ?_
    intro h
    apply hVt
    rw [eq_top_iff]
    intro u _
    have hu : (u : H) ∈ V.map U.subtype := by
      rw [h]
      exact u.2
    obtain ⟨v, hv, hvu⟩ := Submodule.mem_map.mp hu
    have hvu' : v = u := Subtype.ext hvu
    rw [← hvu']
    exact hv
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨S' v, hVi v hv, rfl⟩

theorem inf_or {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (U : Submodule ℂ H) :
    ¬ FiniteDimensional ℂ U ∨ ¬ FiniteDimensional ℂ Uᗮ := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  haveI := h1
  haveI := h2
  apply hH
  have hbot : (U ⊔ Uᗮ)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx1 : x ∈ Uᗮ := Submodule.orthogonal_le le_sup_left hx
    have hx2 : x ∈ Uᗮᗮ := Submodule.orthogonal_le le_sup_right hx
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx1 hx2)
  haveI : CompleteSpace (U ⊔ Uᗮ : Submodule ℂ H) := FiniteDimensional.complete ℂ _
  have htop : U ⊔ Uᗮ = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hbot
  have hfd : FiniteDimensional ℂ (U ⊔ Uᗮ : Submodule ℂ H) := inferInstance
  rw [htop] at hfd
  haveI := hfd
  exact Submodule.topEquiv.finiteDimensional

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro H _ _ _ _ hH T
  have hyp' := hyp
  unfold Hypothesis at hyp'
  obtain ⟨V, hVc, hVb, hVt, hVi⟩ := hyp' H hH T
  haveI : CompleteSpace V := hVc.completeSpace_coe
  rcases inf_or hH V with hinf | hinf
  · obtain ⟨W, hWc, hWb, hWV, hWi⟩ := sub_inv hyp T V hVc hinf hVi
    exact ⟨W, V, hWc, hVc, bot_lt_iff_ne_bot.mpr hWb, hWV, lt_top_iff_ne_top.mpr hVt,
      hWi, hVi⟩
  · have hVi' : ∀ x ∈ Vᗮ, (ContinuousLinearMap.adjoint T) x ∈ Vᗮ := by
      intro x hx
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact Submodule.inner_right_of_mem_orthogonal (hVi u hu) hx
    obtain ⟨W, hWc, hWb, hWV, hWi⟩ :=
      sub_inv hyp (ContinuousLinearMap.adjoint T) Vᗮ (Submodule.isClosed_orthogonal (K := V))
        hinf hVi'
    haveI : CompleteSpace W := hWc.completeSpace_coe
    refine ⟨V, Wᗮ, hVc, Submodule.isClosed_orthogonal (K := W),
      bot_lt_iff_ne_bot.mpr hVb, ?_, ?_, hVi, ?_⟩
    · have hle : V ≤ Wᗮ := by
        have h0 := Submodule.orthogonal_le hWV.le
        rwa [Submodule.orthogonal_orthogonal (K := V)] at h0
      refine lt_of_le_of_ne hle ?_
      intro h
      apply hWV.ne
      rw [h, Submodule.orthogonal_orthogonal (K := W)]
    · rw [lt_top_iff_ne_top]
      intro h
      apply hWb
      rw [eq_bot_iff]
      intro w hw
      have hw' : w ∈ Wᗮ := by
        rw [h]
        exact Submodule.mem_top
      rw [Submodule.mem_bot]
      exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hw hw')
    · intro x hx
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact Submodule.inner_right_of_mem_orthogonal (hWi w hw) hx
