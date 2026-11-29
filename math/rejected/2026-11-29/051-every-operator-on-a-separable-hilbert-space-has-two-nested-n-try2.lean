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
has two strictly nested closed invariant subspaces `⊥ < V < W < ⊤`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V W : Submodule ℂ H,
        IsClosed (V : Set H) ∧ IsClosed (W : Set H) ∧ V ≠ ⊥ ∧ V < W ∧ W ≠ ⊤ ∧
        (∀ x ∈ V, T x ∈ V) ∧ (∀ x ∈ W, T x ∈ W)

-- @@ Proof
open scoped InnerProductSpace

lemma exists_lt_of_infinite (hyp : Hypothesis)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) (hV : IsClosed (V : Set H))
    (hinf : ¬ FiniteDimensional ℂ V) (hTV : ∀ x ∈ V, T x ∈ V) :
    ∃ U : Submodule ℂ H, IsClosed (U : Set H) ∧ U ≠ ⊥ ∧ U < V ∧ ∀ x ∈ U, T x ∈ U := by
  haveI : CompleteSpace V := by
    first
    | exact completeSpace_coe_iff_isComplete.mpr hV.isComplete
    | exact hV.completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace V := by
    first
    | exact inferInstance
    | exact (TopologicalSpace.IsSeparable.mono
        (TopologicalSpace.isSeparable_univ_iff.mpr ‹_›)
        (Set.subset_univ (V : Set H))).separableSpace
  let S : V →L[ℂ] V := (T.comp V.subtypeL).codRestrict V (fun x => hTV x x.2)
  obtain ⟨W, hWc, hWbot, hWtop, hWinv⟩ := hyp (↥V) hinf S
  refine ⟨W.map V.subtype, ?_, ?_, ?_, ?_⟩
  · have hcm : IsClosedMap (fun x : V => (x : H)) := hV.isClosedMap_subtype_val
    have himg : ((W.map V.subtype : Submodule ℂ H) : Set H)
        = (fun x : V => (x : H)) '' (W : Set V) := by
      first
      | exact Submodule.map_coe _ _
      | ext y; simp
    rw [himg]
    exact hcm _ hWc
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
    rw [Submodule.ne_bot_iff]
    refine ⟨(w : H), (Submodule.mem_map).2 ⟨w, hw, rfl⟩, ?_⟩
    intro h
    apply hw0
    first
    | exact Subtype.ext h
    | exact (Submodule.coe_eq_zero).1 h
  · refine lt_of_le_of_ne (Submodule.map_subtype_le V W) ?_
    intro hEq
    apply hWtop
    rw [Submodule.eq_top_iff']
    intro v
    have hv : (v : H) ∈ W.map V.subtype := by rw [hEq]; exact v.2
    obtain ⟨w, hw, hwv⟩ := (Submodule.mem_map).1 hv
    have hwv' : w = v := Subtype.ext hwv
    rw [← hwv']
    exact hw
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_map).1 hx
    refine (Submodule.mem_map).2 ⟨S w, hWinv w hw, ?_⟩
    first
    | rfl
    | simp [S]

lemma orth_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (T : H →L[ℂ] H) (K : Submodule ℂ H) (hK : ∀ x ∈ K, T x ∈ K) :
    ∀ x ∈ Kᗮ, (ContinuousLinearMap.adjoint T) x ∈ Kᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hx (T u) (hK u hu)

lemma orth_invariant' {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (T : H →L[ℂ] H) (K : Submodule ℂ H)
    (hK : ∀ x ∈ K, (ContinuousLinearMap.adjoint T) x ∈ K) :
    ∀ x ∈ Kᗮ, T x ∈ Kᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hx _ (hK u hu)

lemma orth_ne_top {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Submodule ℂ H) (hU : U ≠ ⊥) : Uᗮ ≠ ⊤ := by
  intro h
  apply hU
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hu' : u ∈ Uᗮ := by rw [h]; exact Submodule.mem_top
  have h0 : ⟪u, u⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hu hu'
  exact inner_self_eq_zero.1 h0

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro H _ _ _ _ hH T
  obtain ⟨V, hVc, hVbot, hVtop, hVinv⟩ := hyp H hH T
  by_cases hVf : FiniteDimensional ℂ V
  · haveI : FiniteDimensional ℂ V := hVf
    haveI : CompleteSpace V := by
      first
      | exact FiniteDimensional.completeSpace ℂ V
      | exact FiniteDimensional.complete ℂ V
    have hVo : ¬ FiniteDimensional ℂ (Vᗮ) := by
      intro hVo
      haveI : FiniteDimensional ℂ (Vᗮ) := hVo
      apply hH
      have hsup : V ⊔ Vᗮ = ⊤ := by
        first
        | exact Submodule.sup_orthogonal_of_completeSpace
        | exact (Submodule.isCompl_orthogonal (K := V)).sup_eq_top
        | exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
      have htop : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := by
        rw [← hsup]; infer_instance
      exact LinearEquiv.finiteDimensional Submodule.topEquiv
    obtain ⟨U, hUc, hUbot, hUV, hUinv⟩ :=
      exists_lt_of_infinite hyp (ContinuousLinearMap.adjoint T) Vᗮ
        (Submodule.isClosed_orthogonal V) hVo (orth_invariant T V hVinv)
    refine ⟨V, Uᗮ, hVc, Submodule.isClosed_orthogonal U, hVbot, ?_, ?_, hVinv,
      orth_invariant' T U hUinv⟩
    · have hle : V ≤ Uᗮ :=
        le_trans (Submodule.le_orthogonal_orthogonal V) (Submodule.orthogonal_le hUV.le)
      refine lt_of_le_of_ne hle ?_
      intro hEq
      have h1 : Vᗮ = U := by
        rw [hEq, Submodule.orthogonal_orthogonal_eq_closure,
          IsClosed.submodule_topologicalClosure_eq hUc]
      exact (ne_of_lt hUV) h1.symm
    · exact orth_ne_top U hUbot
  · obtain ⟨U, hUc, hUbot, hUV, hUinv⟩ :=
      exists_lt_of_infinite hyp T V hVc hVf hVinv
    exact ⟨U, V, hUc, hVc, hUbot, hUV, hVtop, hUinv, hVinv⟩

theorem reverse : Result → Hypothesis := by
  intro h
  unfold Hypothesis
  intro H _ _ _ _ hH T
  obtain ⟨V, W, hVc, -, hVbot, hVW, -, hVinv, -⟩ := h H hH T
  exact ⟨V, hVc, hVbot, ne_top_of_lt hVW, hVinv⟩
