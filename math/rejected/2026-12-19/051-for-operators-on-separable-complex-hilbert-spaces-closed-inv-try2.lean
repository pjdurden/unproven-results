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
/-- `V` is a closed subspace invariant under `T`. -/
def IsClosedInvariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) : Prop :=
  IsClosed (V : Set H) ∧ ∀ x ∈ V, T x ∈ V

/-- In a separable complex Hilbert space, if `M ⊆ N` are closed `T`-invariant subspaces
whose relative complement `N ∩ Mᗮ` is not contained in a line, then some closed
`T`-invariant subspace lies strictly between them. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H) (M N : Submodule ℂ H),
    IsClosedInvariant T M → IsClosedInvariant T N → M ≤ N →
    (∀ v : H, ¬ (N ⊓ Mᗮ ≤ Submodule.span ℂ {v})) →
    ∃ L : Submodule ℂ H, IsClosedInvariant T L ∧ M < L ∧ L < N

-- @@ Proof
theorem orth_right {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Submodule ℂ E} {u v : E} (hu : u ∈ K) (hv : v ∈ Kᗮ) : inner ℂ u v = 0 := by
  rw [Submodule.mem_orthogonal] at hv
  exact hv u hu

theorem orth_left {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Submodule ℂ E} {u v : E} (hu : u ∈ K) (hv : v ∈ Kᗮ) : inner ℂ v u = 0 :=
  inner_eq_zero_symm.1 (orth_right hu hv)

theorem key {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (M N K : Submodule ℂ H)
    (hM : IsClosedInvariant T M) (hN : IsClosedInvariant T N) (hMN : M ≤ N)
    (hKN : ∀ x ∈ K, x ∈ N) (hKM : ∀ x ∈ K, x ∈ Mᗮ) (hdec : ∀ x ∈ N, x ∈ Mᗮ → x ∈ K)
    [CompleteSpace K] (V : Submodule ℂ K) (hVc : IsClosed (V : Set K))
    (hVb : V ≠ ⊥) (hVt : V ≠ ⊤)
    (hV : ∀ x ∈ V, ∀ u ∈ Vᗮ, inner ℂ (u : H) (T (x : H)) = 0) :
    ∃ L : Submodule ℂ H, IsClosedInvariant T L ∧ M < L ∧ L < N := by
  haveI : CompleteSpace V := hVc.completeSpace_coe
  haveI : CompleteSpace M := hM.1.completeSpace_coe
  have memL : ∀ x : H, x ∈ N ⊓ (Submodule.map K.subtype Vᗮ)ᗮ ↔
      x ∈ N ∧ ∀ u ∈ Vᗮ, inner ℂ (u : H) x = 0 := by
    intro x
    rw [Submodule.mem_inf, Submodule.mem_orthogonal]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun u hu => h2 _ (Submodule.mem_map_of_mem hu)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact h2 u hu
  have F2 : ∀ x ∈ M, ∀ u ∈ Vᗮ, inner ℂ ((u : K) : H) x = 0 := fun x hx u _ =>
    orth_left hx (hKM _ u.2)
  refine ⟨N ⊓ (Submodule.map K.subtype Vᗮ)ᗮ, ⟨?_, ?_⟩, ?_, ?_⟩
  · first
    | exact hN.1.inter (Submodule.isClosed_orthogonal _)
    | exact hN.1.inter Submodule.isClosed_orthogonal
  · intro x hx
    rw [memL x] at hx
    rw [memL (T x)]
    obtain ⟨hxN, hxo⟩ := hx
    refine ⟨hN.2 x hxN, ?_⟩
    intro u hu
    obtain ⟨m, hm, k, hk, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := M) x
    have hkN : k ∈ N := by
      have h1 : k = (m + k) - m := by abel
      rw [h1]
      exact N.sub_mem hxN (hMN hm)
    have hkK : k ∈ K := hdec k hkN hk
    have hkV : (⟨k, hkK⟩ : K) ∈ V := by
      rw [← Submodule.orthogonal_orthogonal (K := V), Submodule.mem_orthogonal]
      intro w hw
      have h1 := hxo w hw
      rw [inner_add_right, F2 m hm w hw, zero_add] at h1
      first | exact h1 | exact_mod_cast h1 | simpa using h1
    have h2 := hV _ hkV u hu
    rw [map_add, inner_add_right, F2 _ (hM.2 m hm) u hu, zero_add]
    exact h2
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVb
    have hvL : ((v : K) : H) ∈ N ⊓ (Submodule.map K.subtype Vᗮ)ᗮ := by
      rw [memL]
      refine ⟨hKN _ v.2, fun u hu => ?_⟩
      have h := orth_left hv hu
      first | exact h | exact_mod_cast h | simpa using h
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      rw [memL]
      exact ⟨hMN hx, fun u hu => F2 x hx u hu⟩
    · intro h
      have hvM : ((v : K) : H) ∈ M := by rw [h]; exact hvL
      have h0 : ((v : K) : H) = 0 := inner_self_eq_zero.mp (orth_right hvM (hKM _ v.2))
      first
      | exact hv0 (Submodule.coe_eq_zero.mp h0)
      | exact hv0 (Subtype.ext h0)
  · refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have hne : Vᗮ ≠ ⊥ := fun h' => hVt (Submodule.orthogonal_eq_bot_iff.mp h')
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have huL : ((u : K) : H) ∈ N ⊓ (Submodule.map K.subtype Vᗮ)ᗮ := by
      rw [h]
      exact hKN _ u.2
    rw [memL] at huL
    have h0 : ((u : K) : H) = 0 := inner_self_eq_zero.mp (huL.2 u hu)
    first
    | exact hu0 (Submodule.coe_eq_zero.mp h0)
    | exact hu0 (Subtype.ext h0)

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ T M N hM hN hMN hdim
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ H, K = N ⊓ Mᗮ := ⟨_, rfl⟩
  have hKN : ∀ x ∈ K, x ∈ N := fun x hx => by
    rw [hK] at hx
    exact (Submodule.mem_inf.mp hx).1
  have hKM : ∀ x ∈ K, x ∈ Mᗮ := fun x hx => by
    rw [hK] at hx
    exact (Submodule.mem_inf.mp hx).2
  have hdec : ∀ x ∈ N, x ∈ Mᗮ → x ∈ K := fun x h1 h2 => by
    rw [hK]
    exact Submodule.mem_inf.mpr ⟨h1, h2⟩
  have hKc : IsClosed (K : Set H) := by
    rw [hK]
    first
    | exact hN.1.inter (Submodule.isClosed_orthogonal _)
    | exact hN.1.inter Submodule.isClosed_orthogonal
  haveI : CompleteSpace K := hKc.completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace K := by
    first
    | infer_instance
    | exact (TopologicalSpace.isSeparable_of_separableSpace (K : Set H)).separableSpace
  obtain ⟨S, hS⟩ : ∃ S : K →L[ℂ] K,
      ∀ x u : K, inner ℂ (u : H) (T (x : H)) = inner ℂ u (S x) :=
    ⟨(ContinuousLinearMap.adjoint K.subtypeL).comp (T.comp K.subtypeL), fun x u => by
      show inner ℂ (u : H) (T (x : H)) =
        inner ℂ u (ContinuousLinearMap.adjoint K.subtypeL (T (K.subtypeL x)))
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl⟩
  obtain ⟨V, hVc, hVb, hVt, hVinv⟩ : ∃ V : Submodule ℂ K,
      IsClosed (V : Set K) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, S x ∈ V := by
    by_cases hfin : FiniteDimensional ℂ K
    · haveI := hfin
      haveI hnt : Nontrivial K := by
        by_contra hcon
        rw [not_nontrivial_iff_subsingleton] at hcon
        apply hdim 0
        intro x hx
        have hx' : x ∈ K := by rw [hK]; exact hx
        have h1 : (⟨x, hx'⟩ : K) = 0 := Subsingleton.elim _ _
        have h2 : x = 0 := congrArg Subtype.val h1
        rw [h2]
        exact Submodule.zero_mem _
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (S : K →ₗ[ℂ] K)
      obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
      have hSu : S u = c • u := hu.apply_eq_smul
      have hu0 : u ≠ 0 := by
        first | exact hu.2 | exact hu.ne_zero
      refine ⟨Submodule.span ℂ {u}, Submodule.closed_of_finiteDimensional _, ?_, ?_, ?_⟩
      · intro h
        exact hu0 (Submodule.span_singleton_eq_bot.mp h)
      · intro h
        apply hdim (u : H)
        intro x hx
        have hx' : x ∈ K := by rw [hK]; exact hx
        have hmem : (⟨x, hx'⟩ : K) ∈ Submodule.span ℂ {u} := by
          rw [h]
          exact Submodule.mem_top
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
        exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
      · intro x hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, hSu]
        exact Submodule.smul_mem _ _
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    · exact hyp K hfin S
  exact key T M N K hM hN hMN hKN hKM hdec V hVc hVb hVt
    (fun x hx u hu => (hS x u).trans (orth_left (hVinv x hx) hu))
