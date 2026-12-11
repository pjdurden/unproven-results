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
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space has,
for each natural number `n`, a proper closed invariant subspace of dimension at least `n`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ (T : H →L[ℂ] H) (n : ℕ),
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊤ ∧ (n : Cardinal) ≤ Module.rank ℂ V ∧ ∀ x ∈ V, T x ∈ V

-- @@ Proof
lemma ne_top_of_fd {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hinf : ¬ FiniteDimensional ℂ H) (V : Submodule ℂ H) (hV : FiniteDimensional ℂ V) :
    V ≠ ⊤ := by
  rintro rfl
  exact hinf (Module.Finite.equiv Submodule.topEquiv)

lemma le_rank_of_not_fd {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Submodule ℂ H} (h : ¬ FiniteDimensional ℂ V) (m : ℕ) :
    (m : Cardinal) ≤ Module.rank ℂ V := by
  have hal : Cardinal.aleph0 ≤ Module.rank ℂ V := by
    by_contra hc
    have hc' : Module.rank ℂ V < Cardinal.aleph0 := not_le.mp hc
    apply h
    first
    | exact Module.rank_lt_aleph0_iff.mp hc'
    | exact FiniteDimensional.of_rank_lt_aleph0 hc'
    | exact Module.finite_of_rank_lt_aleph0 hc'
  have hm : (m : Cardinal) < Cardinal.aleph0 := by
    first
    | exact Cardinal.natCast_lt_aleph0
    | exact Cardinal.nat_lt_aleph0 m
    | simp
  exact hm.le.trans hal

set_option maxHeartbeats 400000 in
lemma step (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) (V : Submodule ℂ H)
    (hVc : IsClosed (V : Set H)) (hVfin : FiniteDimensional ℂ V)
    (hVT : ∀ x ∈ V, T x ∈ V) :
    ∃ V' : Submodule ℂ H, IsClosed (V' : Set H) ∧ V' ≠ ⊤ ∧ V < V' ∧ ∀ x ∈ V', T x ∈ V' := by
  unfold Hypothesis at hyp
  have : CompleteSpace V := by
    first
    | exact hVc.completeSpace_coe
    | infer_instance
  have : CompleteSpace Vᗮ := by
    first
    | infer_instance
    | exact (Submodule.isClosed_orthogonal V).completeSpace_coe
  have : TopologicalSpace.SeparableSpace Vᗮ := by
    first
    | infer_instance
    | exact (TopologicalSpace.isSeparable_of_separableSpace (Vᗮ : Set H)).separableSpace
    | exact (TopologicalSpace.IsSeparable.of_separableSpace (Vᗮ : Set H)).separableSpace
  have hWinf : ¬ FiniteDimensional ℂ Vᗮ := by
    intro hW
    have h1 : V ⊔ Vᗮ = ⊤ := by
      first
      | exact Submodule.sup_orthogonal_of_completeSpace
      | exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have h2 : FiniteDimensional ℂ ↥(V ⊔ Vᗮ) := inferInstance
    exact ne_top_of_fd hinf _ h2 h1
  have hadjW : ∀ w ∈ Vᗮ, ContinuousLinearMap.adjoint T w ∈ Vᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro u hu
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hw _ (hVT u hu)
  let R : Vᗮ →L[ℂ] Vᗮ :=
    ((ContinuousLinearMap.adjoint T).comp Vᗮ.subtypeL).codRestrict Vᗮ (fun w => hadjW w w.2)
  obtain ⟨U, hUc, hUbot, hUtop, hUR⟩ := hyp (↥Vᗮ) hWinf R
  have : CompleteSpace U := hUc.completeSpace_coe
  have hUperp : Uᗮ ≠ ⊥ := by
    intro h
    apply hUtop
    rwa [Submodule.orthogonal_eq_bot_iff] at h
  obtain ⟨w, hwU, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUperp
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
  refine ⟨(U.map Vᗮ.subtype)ᗮ, Submodule.isClosed_orthogonal _, ?_, ?_, ?_⟩
  · intro htop
    have h1 : Vᗮ.subtype u ∈ U.map Vᗮ.subtype := Submodule.mem_map_of_mem huU
    have h2 : Vᗮ.subtype u ∈ (U.map Vᗮ.subtype)ᗮ := by
      rw [htop]; exact Submodule.mem_top
    have h3 := Submodule.inner_right_of_mem_orthogonal h1 h2
    rw [inner_self_eq_zero] at h3
    first
    | exact hu0 (Submodule.coe_eq_zero.mp h3)
    | exact hu0 (Subtype.ext h3)
  · rw [SetLike.lt_iff_le_and_exists]
    refine ⟨?_, (w : H), ?_, ?_⟩
    · intro v hv
      rw [Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      exact Submodule.inner_left_of_mem_orthogonal hv y.2
    · rw [Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      have h4 := Submodule.inner_right_of_mem_orthogonal hy hwU
      first
      | exact h4
      | (rw [Submodule.coe_inner] at h4; exact h4)
      | simpa using h4
    · intro hwV
      have h5 := Submodule.inner_right_of_mem_orthogonal hwV w.2
      rw [inner_self_eq_zero] at h5
      first
      | exact hw0 (Submodule.coe_eq_zero.mp h5)
      | exact hw0 (Subtype.ext h5)
  · intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have h6 := hx _ (Submodule.mem_map_of_mem (f := Vᗮ.subtype) (hUR y hy))
    first
    | exact h6
    | simpa [R] using h6

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro H _ _ _ _ hinf T n
  induction n with
  | zero =>
    refine ⟨⊥, ?_, ne_top_of_fd hinf ⊥ inferInstance, by simp, ?_⟩
    · first
      | (rw [Submodule.bot_coe]; exact isClosed_singleton)
      | simp
    · intro x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
  | succ n ih =>
    obtain ⟨V, hc, htop, hrank, hinv⟩ := ih
    by_cases hfin : FiniteDimensional ℂ V
    · obtain ⟨V', hc', htop', hlt, hinv'⟩ := step hyp hinf T V hc hfin hinv
      refine ⟨V', hc', htop', ?_, hinv'⟩
      by_cases hfin' : FiniteDimensional ℂ V'
      · have hlt' : Module.finrank ℂ V < Module.finrank ℂ V' := by
          first
          | exact Submodule.finrank_lt_finrank_of_lt hlt
          | exact Submodule.finrank_strictMono hlt
        have e1 : (Module.finrank ℂ V : Cardinal) = Module.rank ℂ V := by
          first
          | exact Module.finrank_eq_rank
          | exact Module.finrank_eq_rank ℂ V
          | exact FiniteDimensional.finrank_eq_rank
          | exact FiniteDimensional.finrank_eq_rank ℂ V
        have e2 : (Module.finrank ℂ V' : Cardinal) = Module.rank ℂ V' := by
          first
          | exact Module.finrank_eq_rank
          | exact Module.finrank_eq_rank ℂ V'
          | exact FiniteDimensional.finrank_eq_rank
          | exact FiniteDimensional.finrank_eq_rank ℂ V'
        rw [← e1] at hrank
        have hn : n ≤ Module.finrank ℂ V := by exact_mod_cast hrank
        have hn' : n + 1 ≤ Module.finrank ℂ V' := by omega
        rw [← e2]
        exact_mod_cast hn'
      · exact le_rank_of_not_fd hfin' _
    · exact ⟨V, hc, htop, le_rank_of_not_fd hfin _, hinv⟩

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Hypothesis
  intro H _ _ _ _ hinf T
  obtain ⟨V, hc, htop, hr, hinv⟩ := hR H hinf T 1
  refine ⟨V, hc, ?_, htop, hinv⟩
  rintro rfl
  first
  | simp at hr
  | (rw [rank_bot] at hr; simp at hr)
  | (rw [rank_bot] at hr; norm_num at hr)
