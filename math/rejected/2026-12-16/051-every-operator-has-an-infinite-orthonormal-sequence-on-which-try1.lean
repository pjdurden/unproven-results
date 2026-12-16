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
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space has an
infinite orthonormal sequence on which all of its powers are simultaneously triangular,
in the same direction. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ e : ℕ → H, Orthonormal ℂ e ∧
        ((∀ k i j : ℕ, i < j → inner ℂ (e j) ((T ^ k) (e i)) = 0) ∨
         (∀ k i j : ℕ, j < i → inner ℂ (e j) ((T ^ k) (e i)) = 0))

-- @@ Proof
theorem decomp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) (x : H) :
    ∃ m ∈ M, x - m ∈ M.orthogonal := by
  haveI : CompleteSpace ↥M := by
    first
      | exact hM.completeSpace_coe
      | exact hM.isComplete.completeSpace_coe
  refine ⟨(((ContinuousLinearMap.adjoint M.subtypeL) x : ↥M) : H), SetLike.coe_mem _, ?_⟩
  rw [Submodule.mem_orthogonal']
  intro u hu
  have h := ContinuousLinearMap.adjoint_inner_left M.subtypeL (⟨u, hu⟩ : ↥M) x
  have h' : inner ℂ (((ContinuousLinearMap.adjoint M.subtypeL) x : ↥M) : H) u
      = inner ℂ x u := h
  rw [inner_sub_left, h', sub_self]

/-- Interpolation: an infinite-dimensional gap between closed invariant subspaces
contains another closed invariant subspace. -/
theorem between (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H) (M N K : Submodule ℂ H)
    (memK : ∀ x, x ∈ K ↔ x ∈ N ∧ x ∈ M.orthogonal)
    (hMc : IsClosed (M : Set H)) (hNc : IsClosed (N : Set H))
    (hMT : ∀ x ∈ M, T x ∈ M) (hNT : ∀ x ∈ N, T x ∈ N) (hMN : M ≤ N)
    (hinf : ¬ FiniteDimensional ℂ ↥K) :
    ∃ W : Submodule ℂ H, IsClosed (W : Set H) ∧ (∀ x ∈ W, T x ∈ W) ∧ M < W ∧ W < N := by
  have hKc : IsClosed (K : Set H) := by
    have hEq : (K : Set H) = (N : Set H) ∩ (M.orthogonal : Set H) := by
      ext x
      exact memK x
    rw [hEq]
    refine hNc.inter ?_
    first
      | exact Submodule.isClosed_orthogonal _
      | exact Submodule.isClosed_orthogonal
  haveI : CompleteSpace ↥K := by
    first
      | exact hKc.completeSpace_coe
      | exact hKc.isComplete.completeSpace_coe
  obtain ⟨P, hP⟩ : ∃ P : H →L[ℂ] ↥K, ∀ (y : H) (k : ↥K),
      inner ℂ ((P y : ↥K) : H) (k : H) = inner ℂ y (k : H) :=
    ⟨ContinuousLinearMap.adjoint K.subtypeL,
      fun y k => ContinuousLinearMap.adjoint_inner_left K.subtypeL k y⟩
  have hPu : ∀ (y : H) (k : ↥K),
      (∀ u : ↥K, inner ℂ (y - (k : H)) (u : H) = 0) → P y = k := by
    intro y k h
    have h1 : inner ℂ (((P y : ↥K) : H) - (k : H)) (((P y : ↥K) : H) - (k : H)) = 0 := by
      have h2 : inner ℂ ((P y : ↥K) : H) (((P y : ↥K) : H) - (k : H))
          = inner ℂ y (((P y : ↥K) : H) - (k : H)) := hP y (P y - k)
      have h3 : inner ℂ (y - (k : H)) (((P y : ↥K) : H) - (k : H)) = 0 := h (P y - k)
      rw [inner_sub_left] at h3 ⊢
      rw [h2]
      exact h3
    have h4 := (inner_self_eq_zero (𝕜 := ℂ)).1 h1
    exact Subtype.ext (sub_eq_zero.1 h4)
  have hPk : ∀ k : ↥K, P (k : H) = k := fun k =>
    hPu _ _ (fun u => by rw [sub_self, inner_zero_left])
  haveI : TopologicalSpace.SeparableSpace ↥K := by
    have hs : Function.Surjective P := fun k => ⟨(k : H), hPk k⟩
    first
      | exact hs.denseRange.separableSpace P.continuous
      | exact (TopologicalSpace.IsSeparable.of_separableSpace (K : Set H)).separableSpace
  have hPM : ∀ x ∈ M, P x = 0 := by
    intro x hx
    refine hPu x 0 (fun u => ?_)
    rw [show ((0 : ↥K) : H) = 0 from rfl, sub_zero]
    exact Submodule.inner_right_of_mem_orthogonal hx ((memK _).1 u.2).2
  have hdec : ∀ x ∈ N, x - ((P x : ↥K) : H) ∈ M := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := decomp M hMc x
    have hk : x - m ∈ K := (memK _).2 ⟨N.sub_mem hx (hMN hm), hxm⟩
    have hPx : P x = ⟨x - m, hk⟩ := by
      refine hPu _ _ (fun u => ?_)
      show inner ℂ (x - (x - m)) (u : H) = 0
      rw [sub_sub_cancel]
      exact Submodule.inner_right_of_mem_orthogonal hm ((memK _).1 u.2).2
    rw [hPx]
    show x - (x - m) ∈ M
    rw [sub_sub_cancel]
    exact hm
  obtain ⟨V, hVc, hVb, hVt, hVT⟩ := hyp (↥K) hinf (P.comp (T.comp K.subtypeL))
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ H, ∀ x, x ∈ W ↔ x ∈ N ∧ P x ∈ V :=
    ⟨N ⊓ V.comap (P : H →ₗ[ℂ] ↥K), fun x => by
      first
        | exact Iff.rfl
        | simp⟩
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · have hEq : (W : Set H) = (N : Set H) ∩ P ⁻¹' (V : Set ↥K) := by
      ext x
      exact hW x
    rw [hEq]
    exact hNc.inter (hVc.preimage P.continuous)
  · intro x hx
    obtain ⟨hxN, hxV⟩ := (hW x).1 hx
    refine (hW _).2 ⟨hNT x hxN, ?_⟩
    have h1 : P (T x) = P (T ((P x : ↥K) : H)) := by
      have h2 := hPM _ (hMT _ (hdec x hxN))
      rw [map_sub T, map_sub P] at h2
      exact sub_eq_zero.1 h2
    rw [h1]
    exact hVT (P x) hxV
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVb
    refine SetLike.lt_iff_le_and_exists.2
      ⟨fun x hx => (hW x).2 ⟨hMN hx, ?_⟩, (v : H),
        (hW _).2 ⟨((memK _).1 v.2).1, ?_⟩, ?_⟩
    · rw [hPM x hx]
      exact V.zero_mem
    · rw [hPk]
      exact hv
    · intro hvM
      apply hv0
      have h0 : inner ℂ (v : H) (v : H) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hvM ((memK _).1 v.2).2
      exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).1 h0)
  · obtain ⟨k, hk⟩ : ∃ k : ↥K, k ∉ V := by
      by_contra h
      exact hVt (Submodule.eq_top_iff'.2
        (fun x => Classical.byContradiction (fun hx => h ⟨x, hx⟩)))
    refine SetLike.lt_iff_le_and_exists.2
      ⟨fun x hx => ((hW x).1 hx).1, (k : H), ((memK _).1 k.2).1, fun h => hk ?_⟩
    have h2 := ((hW _).1 h).2
    rw [hPk] at h2
    exact h2

theorem exists_seq {α : Type} (r : α → α → Prop) (S : α → Prop) (a : α) (ha : S a)
    (h : ∀ a, S a → ∃ b, S b ∧ r a b) :
    ∃ f : ℕ → α, ∀ n, S (f n) ∧ r (f n) (f (n + 1)) := by
  have h' : ∀ x : {a // S a}, ∃ y : {a // S a}, r x.1 y.1 := by
    intro x
    obtain ⟨b, hb, hr⟩ := h x.1 x.2
    exact ⟨⟨b, hb⟩, hr⟩
  choose g hg using h'
  refine ⟨fun n => (g^[n] ⟨a, ha⟩).1, fun n => ⟨(g^[n] ⟨a, ha⟩).2, ?_⟩⟩
  show r (g^[n] ⟨a, ha⟩).1 (g^[n + 1] ⟨a, ha⟩).1
  rw [Function.iterate_succ_apply']
  exact hg _

/-- Closed and invariant under `T`. -/
def Good {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) : Prop :=
  IsClosed (V : Set H) ∧ ∀ x ∈ V, T x ∈ V

theorem gap_infinite {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W N : Submodule ℂ H) (hWc : IsClosed (W : Set H)) (hWN : W ≤ N)
    (hW : FiniteDimensional ℂ ↥W) (hN : ¬ FiniteDimensional ℂ ↥N) :
    ¬ FiniteDimensional ℂ ↥(N ⊓ W.orthogonal) := by
  intro h
  apply hN
  haveI := hW
  haveI := h
  haveI : FiniteDimensional ℂ ↥(W ⊔ (N ⊓ W.orthogonal)) := by
    first
      | infer_instance
      | exact Submodule.finiteDimensional_sup _ _
  have hle : N ≤ W ⊔ (N ⊓ W.orthogonal) := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := decomp W hWc x
    exact Submodule.mem_sup.2
      ⟨m, hm, x - m, Submodule.mem_inf.2 ⟨N.sub_mem hx (hWN hm), hxm⟩, by abel⟩
  exact Submodule.finiteDimensional_of_le hle

theorem exists_chain (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (∃ V : ℕ → Submodule ℂ H, (∀ n, Good T (V n)) ∧ ∀ n, V n < V (n + 1)) ∨
    (∃ V : ℕ → Submodule ℂ H, (∀ n, Good T (V n)) ∧ ∀ n, V (n + 1) < V n) := by
  by_cases hA : ∀ N : Submodule ℂ H, (Good T N ∧ ¬ FiniteDimensional ℂ ↥N) →
      ∃ N' : Submodule ℂ H, (Good T N' ∧ ¬ FiniteDimensional ℂ ↥N') ∧ N' < N
  · right
    have htop : Good T (⊤ : Submodule ℂ H) ∧
        ¬ FiniteDimensional ℂ ↥(⊤ : Submodule ℂ H) := by
      refine ⟨⟨?_, fun x _ => Submodule.mem_top⟩, ?_⟩
      · have hEq : ((⊤ : Submodule ℂ H) : Set H) = Set.univ := by
          ext x
          simp
        rw [hEq]
        exact isClosed_univ
      · intro h
        haveI := h
        apply hH
        first
          | exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := H))
          | exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H))
    obtain ⟨f, hf⟩ := exists_seq (fun a b : Submodule ℂ H => b < a)
      (fun N : Submodule ℂ H => Good T N ∧ ¬ FiniteDimensional ℂ ↥N) ⊤ htop hA
    exact ⟨f, fun n => (hf n).1.1, fun n => (hf n).2⟩
  · left
    have hB : ∃ N : Submodule ℂ H, (Good T N ∧ ¬ FiniteDimensional ℂ ↥N) ∧
        ∀ N' : Submodule ℂ H, Good T N' → N' < N → FiniteDimensional ℂ ↥N' := by
      by_contra hB
      apply hA
      intro N hN
      by_contra hC
      exact hB ⟨N, hN, fun N' hg hlt =>
        Classical.byContradiction (fun hfd => hC ⟨N', ⟨hg, hfd⟩, hlt⟩)⟩
    obtain ⟨N, ⟨hNg, hNi⟩, hmin⟩ := hB
    have hbotc : IsClosed ((⊥ : Submodule ℂ H) : Set H) := by
      have hEq : ((⊥ : Submodule ℂ H) : Set H) = {0} := by
        ext x
        simp
      rw [hEq]
      exact isClosed_singleton
    have hbot : Good T (⊥ : Submodule ℂ H) ∧ (⊥ : Submodule ℂ H) ≤ N ∧
        ¬ FiniteDimensional ℂ ↥(N ⊓ (⊥ : Submodule ℂ H).orthogonal) := by
      refine ⟨⟨hbotc, ?_⟩, bot_le, gap_infinite ⊥ N hbotc bot_le inferInstance hNi⟩
      intro x hx
      have hx0 : x = 0 := (Submodule.mem_bot ℂ).1 hx
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
    have hstep : ∀ M : Submodule ℂ H,
        (Good T M ∧ M ≤ N ∧ ¬ FiniteDimensional ℂ ↥(N ⊓ M.orthogonal)) →
        ∃ W : Submodule ℂ H,
          (Good T W ∧ W ≤ N ∧ ¬ FiniteDimensional ℂ ↥(N ⊓ W.orthogonal)) ∧ M < W := by
      rintro M ⟨hMg, hMN, hMi⟩
      obtain ⟨W, hWc, hWT, hMW, hWN⟩ := between hyp T M N (N ⊓ M.orthogonal)
        (fun x => Submodule.mem_inf) hMg.1 hNg.1 hMg.2 hNg.2 hMN hMi
      exact ⟨W, ⟨⟨hWc, hWT⟩, hWN.le,
        gap_infinite W N hWc hWN.le (hmin W ⟨hWc, hWT⟩ hWN) hNi⟩, hMW⟩
    obtain ⟨f, hf⟩ := exists_seq (fun a b : Submodule ℂ H => a < b)
      (fun M : Submodule ℂ H =>
        Good T M ∧ M ≤ N ∧ ¬ FiniteDimensional ℂ ↥(N ⊓ M.orthogonal)) ⊥ hbot hstep
    exact ⟨f, fun n => (hf n).1.1, fun n => (hf n).2⟩

theorem unit_gap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M N : Submodule ℂ H) (hMc : IsClosed (M : Set H)) (hMN : M < N) :
    ∃ e : H, ‖e‖ = 1 ∧ e ∈ N ∧ e ∈ M.orthogonal := by
  obtain ⟨hle, x, hxN, hxM⟩ := SetLike.lt_iff_le_and_exists.1 hMN
  obtain ⟨m, hm, hxm⟩ := decomp M hMc x
  have hy : x - m ≠ 0 := by
    intro h
    apply hxM
    rw [sub_eq_zero.1 h]
    exact hm
  refine ⟨((‖x - m‖ : ℝ) : ℂ)⁻¹ • (x - m), ?_,
    N.smul_mem _ (N.sub_mem hxN (hle hm)), Submodule.smul_mem _ _ hxm⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)

theorem pow_mem_good {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) (hV : ∀ x ∈ V, T x ∈ V) (k : ℕ) :
    ∀ x ∈ V, (T ^ k) x ∈ V := by
  induction k with
  | zero =>
    intro x hx
    rw [pow_zero]
    exact hx
  | succ k ih =>
    intro x hx
    rw [pow_succ']
    exact hV _ (ih x hx)

theorem orthonormal_of_lt {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H) (h1 : ∀ n, ‖e n‖ = 1)
    (h : ∀ i j : ℕ, i < j → inner ℂ (e j) (e i) = 0) : Orthonormal ℂ e := by
  refine ⟨h1, ?_⟩
  intro i j hij
  rcases Nat.lt_or_gt_of_ne hij with h2 | h2
  · exact inner_eq_zero_symm.1 (h i j h2)
  · exact h j i h2

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ hH T
  rcases exists_chain hyp hH T with ⟨V, hg, hlt⟩ | ⟨V, hg, hlt⟩
  · have hmono : Monotone V := monotone_nat_of_le_succ (fun n => (hlt n).le)
    choose e he1 heN heM using fun n => unit_gap (V n) (V (n + 1)) (hg n).1 (hlt n)
    have key : ∀ k i j : ℕ, i < j → inner ℂ (e j) ((T ^ k) (e i)) = 0 := by
      intro k i j hij
      have hmem : (T ^ k) (e i) ∈ V j :=
        hmono (Nat.succ_le_of_lt hij) (pow_mem_good T _ (hg (i + 1)).2 k _ (heN i))
      exact Submodule.inner_left_of_mem_orthogonal hmem (heM j)
    refine ⟨e, orthonormal_of_lt e he1 (fun i j hij => ?_), Or.inl key⟩
    have h0 := key 0 i j hij
    rw [pow_zero] at h0
    exact h0
  · have hanti : Antitone V := antitone_nat_of_succ_le (fun n => (hlt n).le)
    choose e he1 heN heM using fun n => unit_gap (V (n + 1)) (V n) (hg (n + 1)).1 (hlt n)
    have key : ∀ k i j : ℕ, j < i → inner ℂ (e j) ((T ^ k) (e i)) = 0 := by
      intro k i j hij
      have hmem : (T ^ k) (e i) ∈ V (j + 1) :=
        hanti (Nat.succ_le_of_lt hij) (pow_mem_good T _ (hg i).2 k _ (heN i))
      exact Submodule.inner_left_of_mem_orthogonal hmem (heM j)
    refine ⟨e, orthonormal_of_lt e he1 (fun i j hij => ?_), Or.inr key⟩
    have h0 := key 0 j i hij
    rw [pow_zero] at h0
    exact inner_eq_zero_symm.1 h0

theorem subspace_of_pair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x y : H) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ∀ k : ℕ, inner ℂ y ((T ^ k) x) = 0) :
    ∃ V : Submodule ℂ H,
      IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ z ∈ V, T z ∈ V := by
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ H,
      ∀ z, z ∈ V ↔ ∀ k : ℕ, inner ℂ y ((T ^ k) z) = 0 := by
    refine ⟨{ carrier := {z | ∀ k : ℕ, inner ℂ y ((T ^ k) z) = 0}
              add_mem' := ?_
              zero_mem' := ?_
              smul_mem' := ?_ }, fun z => Iff.rfl⟩
    · intro a b ha hb k
      have ha' : inner ℂ y ((T ^ k) a) = 0 := ha k
      have hb' : inner ℂ y ((T ^ k) b) = 0 := hb k
      show inner ℂ y ((T ^ k) (a + b)) = 0
      rw [map_add, inner_add_right, ha', hb', add_zero]
    · intro k
      show inner ℂ y ((T ^ k) (0 : H)) = 0
      rw [map_zero, inner_zero_right]
    · intro c a ha k
      have ha' : inner ℂ y ((T ^ k) a) = 0 := ha k
      show inner ℂ y ((T ^ k) (c • a)) = 0
      rw [map_smul, inner_smul_right, ha', mul_zero]
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · have hEq : (V : Set H) = ⋂ k : ℕ, {z : H | inner ℂ y ((T ^ k) z) = 0} := by
      ext z
      rw [Set.mem_iInter]
      exact hV z
    rw [hEq]
    refine isClosed_iInter (fun k => ?_)
    have hc : Continuous (fun z : H => inner ℂ y ((T ^ k) z)) := by
      first
        | exact (innerSL ℂ y).continuous.comp (T ^ k).continuous
        | fun_prop
    exact isClosed_eq hc continuous_const
  · intro h
    have hxV : x ∈ V := (hV x).2 hxy
    rw [h] at hxV
    exact hx ((Submodule.mem_bot ℂ).1 hxV)
  · intro h
    have hyV : y ∈ V := by
      rw [h]
      exact Submodule.mem_top
    have h0 := (hV y).1 hyV 0
    rw [pow_zero] at h0
    have h1 : inner ℂ y y = 0 := h0
    exact hy ((inner_self_eq_zero (𝕜 := ℂ)).1 h1)
  · intro z hz
    refine (hV _).2 (fun k => ?_)
    have h := (hV z).1 hz (k + 1)
    rw [pow_succ] at h
    exact h

theorem reverse : Result → Hypothesis := by
  intro res H _ _ _ _ hH T
  obtain ⟨e, he, h⟩ := res H hH T
  have hne : ∀ n, e n ≠ 0 := by
    intro n h0
    have h1 := he.1 n
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  rcases h with h | h
  · exact subspace_of_pair T (e 0) (e 1) (hne 0) (hne 1) (fun k => h k 0 1 Nat.zero_lt_one)
  · exact subspace_of_pair T (e 1) (e 0) (hne 1) (hne 0) (fun k => h k 1 0 Nat.zero_lt_one)
