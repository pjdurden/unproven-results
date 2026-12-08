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
/-- Any bounded operator on an arbitrary complex normed space `K` that factors as
`A ∘ B` through a separable infinite-dimensional complex Hilbert space `H`, with
`B : K → H` of dense range and `A : H → K` injective, has a closed invariant
subspace other than `{0}` and `K`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
      (A : H →L[ℂ] K) (B : K →L[ℂ] H),
      Function.Injective A → DenseRange B →
      ∃ N : Submodule ℂ K,
        IsClosed (N : Set K) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ∀ x ∈ N, A (B x) ∈ N

-- @@ Proof
lemma tc_le {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {s t : Submodule ℂ K} (h : s ≤ t) (ht : IsClosed (t : Set K)) :
    s.topologicalClosure ≤ t := by
  intro x hx
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  exact SetLike.mem_coe.mp
    (closure_minimal (fun y hy => SetLike.mem_coe.mpr (h (SetLike.mem_coe.mp hy))) ht hx)

lemma mem_tc {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {s : Submodule ℂ K} {x : K} (hx : x ∈ s) : x ∈ s.topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact subset_closure (SetLike.mem_coe.mpr hx)

lemma tc_closed {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (s : Submodule ℂ K) : IsClosed (s.topologicalClosure : Set K) := by
  rw [Submodule.topologicalClosure_coe]
  exact isClosed_closure

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro H _ _ _ _ hH K _ _ A B hA hB
  obtain ⟨M, hMc, hMbot, hMtop, hMinv⟩ := hyp H hH (B.comp A)
  have hBA : ∀ m ∈ M, B (A m) ∈ M := fun m hm => hMinv m hm
  have hle : M.map (A : H →ₗ[ℂ] K) ≤ M.comap (B : K →ₗ[ℂ] H) := by
    rintro y ⟨m, hm, rfl⟩
    exact hBA m hm
  have hcl : IsClosed ((M.comap (B : K →ₗ[ℂ] H) : Submodule ℂ K) : Set K) :=
    hMc.preimage B.continuous
  have hNle := tc_le hle hcl
  refine ⟨(M.map (A : H →ₗ[ℂ] K)).topologicalClosure, tc_closed _, ?_, ?_, ?_⟩
  · obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMbot
    intro hbot
    have hAm : (A : H →ₗ[ℂ] K) m ∈ (M.map (A : H →ₗ[ℂ] K)).topologicalClosure :=
      mem_tc (Submodule.mem_map_of_mem (f := (A : H →ₗ[ℂ] K)) hm)
    rw [hbot, Submodule.mem_bot] at hAm
    have hAm' : A m = 0 := hAm
    exact hm0 (hA (by rw [hAm', map_zero]))
  · intro htop
    apply hMtop
    have hsub : Set.range B ⊆ (M : Set H) := by
      rintro _ ⟨k, rfl⟩
      have hk : k ∈ (M.map (A : H →ₗ[ℂ] K)).topologicalClosure := by
        rw [htop]; exact Submodule.mem_top
      exact hNle hk
    have hall : closure (Set.range B) ⊆ (M : Set H) := closure_minimal hsub hMc
    rw [Dense.closure_eq hB] at hall
    exact Submodule.eq_top_iff'.mpr fun x => hall (Set.mem_univ x)
  · have hinv : M.map (A : H →ₗ[ℂ] K) ≤
        ((M.map (A : H →ₗ[ℂ] K)).topologicalClosure).comap
          ((A.comp B : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
      rintro y ⟨m, hm, rfl⟩
      show (A : H →ₗ[ℂ] K) (B (A m)) ∈ (M.map (A : H →ₗ[ℂ] K)).topologicalClosure
      exact mem_tc (Submodule.mem_map_of_mem (f := (A : H →ₗ[ℂ] K)) (hBA m hm))
    have hclosed : IsClosed ((((M.map (A : H →ₗ[ℂ] K)).topologicalClosure).comap
          ((A.comp B : K →L[ℂ] K) : K →ₗ[ℂ] K) : Submodule ℂ K) : Set K) :=
      (tc_closed (M.map (A : H →ₗ[ℂ] K))).preimage (A.comp B).continuous
    intro x hx
    exact tc_le hinv hclosed hx

theorem reverse : Result → Hypothesis := by
  intro hres
  unfold Hypothesis
  intro H _ _ _ _ hH T
  have hpos : (0 : ℝ) < ‖T‖ + 1 := by positivity
  let c : ℂ := ((‖T‖ + 1 : ℝ) : ℂ)
  have hc : ‖c‖ = ‖T‖ + 1 := by
    show ‖((‖T‖ + 1 : ℝ) : ℂ)‖ = ‖T‖ + 1
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hAinj : Function.Injective (T - c • ContinuousLinearMap.id ℂ H) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : T x = c • x := by
      have h0 : T x - c • x = 0 := by simpa using hx
      exact sub_eq_zero.mp h0
    have h2 : ‖T x‖ = (‖T‖ + 1) * ‖x‖ := by rw [h1, norm_smul, hc]
    have h3 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    have h4 : ‖x‖ ≤ 0 := by nlinarith [norm_nonneg x]
    exact norm_le_zero_iff.mp h4
  obtain ⟨N, hNc, hNbot, hNtop, hNinv⟩ :=
    hres H hH H (T - c • ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.id ℂ H) hAinj
      (Function.Surjective.denseRange (fun y => ⟨y, rfl⟩))
  refine ⟨N, hNc, hNbot, hNtop, fun x hx => ?_⟩
  have hx' : (T - c • ContinuousLinearMap.id ℂ H) x ∈ N := hNinv x hx
  have hTx : T x = (T - c • ContinuousLinearMap.id ℂ H) x + c • x := by simp
  rw [hTx]
  exact N.add_mem hx' (N.smul_mem c hx)
