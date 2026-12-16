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
/-- `x` is a cyclic vector for `T`: the linear combinations of `x, T x, T^2 x, ...`
are dense in the whole space. -/
def IsCyclicVec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : Prop :=
  Dense ((Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) : Submodule ℂ H) : Set H)

/-- If the cyclic vectors of a bounded operator `T` contain a nonempty open set, then a
vector is cyclic exactly when it is not orthogonal to any eigenvector of the adjoint. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H),
    (∃ U : Set H, IsOpen U ∧ U.Nonempty ∧ ∀ u ∈ U, IsCyclicVec T u) →
    ∀ x : H, IsCyclicVec T x ↔
      ∀ (y : H) (c : ℂ), y ≠ 0 → ContinuousLinearMap.adjoint T y = c • y →
        inner ℂ y x ≠ 0

-- @@ Proof
abbrev orbSpan {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)

/-- A closed invariant subspace containing a cyclic vector is everything. -/
lemma eq_top_of_cyclic {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {x : H} (hx : IsCyclicVec T x) (N : Submodule ℂ H)
    (hc : IsClosed (N : Set H)) (hT : ∀ v ∈ N, T v ∈ N) (hxN : x ∈ N) : N = ⊤ := by
  have hpow : ∀ n : ℕ, (T ^ n) x ∈ N := by
    intro n
    induction n with
    | zero => simpa using hxN
    | succ n ih =>
      have h : (T ^ (n + 1)) x = T ((T ^ n) x) := by
        rw [pow_succ']
        rfl
      rw [h]
      exact hT _ ih
  have hspan : orbSpan T x ≤ N := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    exact hpow n
  have hx' : Dense ((orbSpan T x : Submodule ℂ H) : Set H) := hx
  have hd : Dense (N : Set H) := hx'.mono (fun v hv => hspan hv)
  have huniv : (N : Set H) = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  refine Submodule.eq_top_iff'.2 (fun v => ?_)
  have hv : v ∈ (N : Set H) := by
    rw [huniv]
    exact Set.mem_univ v
  exact hv

lemma closure_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (S : Submodule ℂ H) (h : ∀ v ∈ S, T v ∈ S) :
    ∀ v ∈ S.topologicalClosure, T v ∈ S.topologicalClosure := by
  intro v hv
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv ⊢
  exact map_mem_closure T.continuous hv (fun w hw => h w hw)

lemma orbSpan_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : ∀ v ∈ orbSpan T x, T v ∈ orbSpan T x := by
  have hle : orbSpan T x ≤ (orbSpan T x).comap (T : H →ₗ[ℂ] H) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    show T ((T ^ n) x) ∈ orbSpan T x
    have h : T ((T ^ n) x) = (T ^ (n + 1)) x := by
      rw [pow_succ']
      rfl
    rw [h]
    exact Submodule.subset_span ⟨n + 1, rfl⟩
  intro v hv
  exact hle hv

lemma self_mem_orbSpan {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : x ∈ orbSpan T x :=
  Submodule.subset_span ⟨0, by simp⟩

lemma closure_ne_top {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {x : H} (hx : ¬ IsCyclicVec T x) :
    (orbSpan T x).topologicalClosure ≠ ⊤ := by
  intro h
  apply hx
  have hd : Dense ((orbSpan T x : Submodule ℂ H) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 h
  exact hd

/-- Zorn step: a non-cyclic vector lies in a maximal proper closed invariant subspace,
as soon as the cyclic vectors contain an open set. -/
lemma exists_maximal_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (U : Set H) (hU : IsOpen U) (u : H) (hu : u ∈ U)
    (hUc : ∀ v ∈ U, IsCyclicVec T v) (x : H) (hx : ¬ IsCyclicVec T x) :
    ∃ M : Submodule ℂ H, x ∈ M ∧ IsClosed (M : Set H) ∧ (∀ v ∈ M, T v ∈ M) ∧ u ∉ M ∧
      ∀ M' : Submodule ℂ H, IsClosed (M' : Set H) → (∀ v ∈ M', T v ∈ M') →
        M ≤ M' → M' ≠ ⊤ → M' ≤ M := by
  have hz : ∃ M, Maximal (· ∈ {N : Submodule ℂ H | x ∈ N ∧ IsClosed (N : Set H) ∧
      (∀ v ∈ N, T v ∈ N) ∧ u ∉ N}) M := by
    apply zorn_le₀
    intro c hcs hchain
    rcases c.eq_empty_or_nonempty with hce | hne
    · refine ⟨(orbSpan T x).topologicalClosure, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact Submodule.le_topologicalClosure _ (self_mem_orbSpan T x)
      · exact Submodule.isClosed_topologicalClosure _
      · exact closure_inv T _ (orbSpan_inv T x)
      · intro huN
        exact closure_ne_top hx (eq_top_of_cyclic (hUc u hu) _
          (Submodule.isClosed_topologicalClosure _)
          (closure_inv T _ (orbSpan_inv T x)) huN)
      · intro z hzc
        rw [hce] at hzc
        exact absurd hzc (Set.notMem_empty z)
    · have hmem : ∀ z : H, z ∈ sSup c ↔ ∃ N ∈ c, z ∈ N := fun z =>
        Submodule.mem_sSup_of_directed hne hchain.directedOn
      refine ⟨(sSup c).topologicalClosure, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨N, hN⟩ := hne
        exact Submodule.le_topologicalClosure _ ((hmem x).2 ⟨N, hN, (hcs hN).1⟩)
      · exact Submodule.isClosed_topologicalClosure _
      · apply closure_inv
        intro v hv
        obtain ⟨N, hN, hvN⟩ := (hmem v).1 hv
        exact (hmem (T v)).2 ⟨N, hN, (hcs hN).2.2.1 v hvN⟩
      · intro huN
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at huN
        obtain ⟨w, hwU, hwS⟩ := mem_closure_iff.1 huN U hU hu
        obtain ⟨N, hN, hwN⟩ := (hmem w).1 hwS
        have hNs := hcs hN
        have htop : N = ⊤ := eq_top_of_cyclic (hUc w hwU) N hNs.2.1 hNs.2.2.1 hwN
        apply hNs.2.2.2
        rw [htop]
        exact Submodule.mem_top
      · intro z hzc
        exact le_trans (le_sSup hzc) (Submodule.le_topologicalClosure _)
  obtain ⟨M, hM⟩ := hz
  have hMs := hM.1
  refine ⟨M, hMs.1, hMs.2.1, hMs.2.2.1, hMs.2.2.2, ?_⟩
  intro M' hc' hT' hle hne
  have hM's : M' ∈ {N : Submodule ℂ H | x ∈ N ∧ IsClosed (N : Set H) ∧
      (∀ v ∈ N, T v ∈ N) ∧ u ∉ N} :=
    ⟨hle hMs.1, hc', hT', fun huM => hne (eq_top_of_cyclic (hUc u hu) M' hc' hT' huM)⟩
  exact hM.2 hM's hle

lemma separable_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] (K : Submodule ℂ H) :
    TopologicalSpace.SeparableSpace K := by
  first
  | exact (TopologicalSpace.IsSeparable.of_separableSpace (K : Set H)).separableSpace
  | (haveI := UniformSpace.secondCountable_of_separable H; infer_instance)

/-- The step using the hypothesis: a nonzero closed invariant subspace with no smaller
nonzero invariant subspace (in the orthogonal sense) contains an eigenvector. -/
lemma minimal_eigen (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (B : H →L[ℂ] H) (K : Submodule ℂ H) (hKc : IsClosed (K : Set H)) (hK0 : K ≠ ⊥)
    (hKB : ∀ y ∈ K, B y ∈ K)
    (hmin : ∀ L : Submodule ℂ H, (∀ y ∈ L, B y ∈ L) → L ≤ K → L ≠ ⊥ →
      ∀ w ∈ K, (∀ l ∈ L, inner ℂ l w = 0) → w = 0) :
    ∃ y ∈ K, ∃ c : ℂ, y ≠ 0 ∧ B y = c • y := by
  obtain ⟨A, hA⟩ : ∃ A : K →L[ℂ] K, ∀ y : K, ((A y : K) : H) = B (y : H) :=
    ⟨(B.comp K.subtypeL).codRestrict K (fun y => hKB y y.2), fun y => rfl⟩
  by_cases hf : FiniteDimensional ℂ K
  · haveI : Nontrivial K := (Submodule.nontrivial_iff_ne_bot).2 hK0
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((A : K →ₗ[ℂ] K) : Module.End ℂ K)
    obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
    refine ⟨(y : H), y.2, c, ?_, ?_⟩
    · intro h
      exact hy.2 (Subtype.ext h)
    · have h := hy.apply_eq_smul
      have h2 := congrArg Subtype.val h
      exact (hA y).symm.trans h2
  · exfalso
    haveI : CompleteSpace K := hKc.completeSpace_coe
    haveI : TopologicalSpace.SeparableSpace K := separable_sub K
    obtain ⟨V, hVc, hV0, hVt, hVA⟩ := hyp K hf A
    haveI : CompleteSpace V := hVc.completeSpace_coe
    have hperp : V.orthogonal ≠ ⊥ := fun h => hVt (Submodule.orthogonal_eq_bot_iff.1 h)
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
    apply hw0
    have hwz : (w : H) = 0 := by
      refine hmin (V.map K.subtype) ?_ ?_ ?_ (w : H) w.2 ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨A v, hVA v hv, hA v⟩
      · rintro _ ⟨v, _, rfl⟩
        exact v.2
      · intro h
        apply hV0
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hm : (v : H) ∈ V.map K.subtype := ⟨v, hv, rfl⟩
        rw [h] at hm
        exact Subtype.ext ((Submodule.mem_bot ℂ).1 hm)
      · rintro _ ⟨v, hv, rfl⟩
        have h := (Submodule.mem_orthogonal V w).1 hw v hv
        first
        | exact h
        | simpa using h
    exact Subtype.ext hwz

lemma exists_eigen (hyp : Hypothesis) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H) (U : Set H) (hU : IsOpen U) (u : H) (hu : u ∈ U)
    (hUc : ∀ v ∈ U, IsCyclicVec T v) (x : H) (hx : ¬ IsCyclicVec T x) :
    ∃ (y : H) (c : ℂ), y ≠ 0 ∧ ContinuousLinearMap.adjoint T y = c • y ∧
      inner ℂ y x = 0 := by
  obtain ⟨M, hxM, hMc, hMT, huM, hmax⟩ := exists_maximal_inv T U hU u hu hUc x hx
  haveI : CompleteSpace M := hMc.completeSpace_coe
  have hK0 : M.orthogonal ≠ ⊥ := by
    intro h
    have htop : M = ⊤ := Submodule.orthogonal_eq_bot_iff.1 h
    apply huM
    rw [htop]
    exact Submodule.mem_top
  have hKB : ∀ y ∈ M.orthogonal, ContinuousLinearMap.adjoint T y ∈ M.orthogonal := by
    intro y hy
    rw [Submodule.mem_orthogonal]
    intro m hm
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal M y).1 hy (T m) (hMT m hm)
  obtain ⟨y, hyK, c, hy0, hyc⟩ := minimal_eigen hyp (ContinuousLinearMap.adjoint T)
    M.orthogonal (Submodule.isClosed_orthogonal M) hK0 hKB (by
      intro L hL hLK hL0 w hwK hwL
      have hinv : ∀ v ∈ L.orthogonal, T v ∈ L.orthogonal := by
        intro v hv
        rw [Submodule.mem_orthogonal]
        intro l hl
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact (Submodule.mem_orthogonal L v).1 hv _ (hL l hl)
      have hle : M ≤ L.orthogonal := by
        intro m hm
        rw [Submodule.mem_orthogonal]
        intro l hl
        exact (Submodule.mem_orthogonal' M l).1 (hLK hl) m hm
      have hne : L.orthogonal ≠ ⊤ := by
        intro h
        obtain ⟨l, hl, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
        have hlt : l ∈ L.orthogonal := by
          rw [h]
          exact Submodule.mem_top
        exact hl0 ((inner_self_eq_zero (𝕜 := ℂ)).1
          ((Submodule.mem_orthogonal L l).1 hlt l hl))
      have hwM : w ∈ M :=
        hmax L.orthogonal (Submodule.isClosed_orthogonal L) hinv hle hne
          ((Submodule.mem_orthogonal L w).2 hwL)
      exact (inner_self_eq_zero (𝕜 := ℂ)).1
        ((Submodule.mem_orthogonal M w).1 hwK w hwM))
  exact ⟨y, c, hy0, hyc, (Submodule.mem_orthogonal' M y).1 hyK x hxM⟩

lemma perp_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (y : H) (c : ℂ) (hyc : ContinuousLinearMap.adjoint T y = c • y) :
    ∀ v ∈ (Submodule.span ℂ ({y} : Set H)).orthogonal,
      T v ∈ (Submodule.span ℂ ({y} : Set H)).orthogonal := by
  intro v hv
  have hv' : inner ℂ y v = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, hyc, inner_smul_left, hv', mul_zero]

lemma perp_ne_top {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (y : H) (hy : y ≠ 0) : (Submodule.span ℂ ({y} : Set H)).orthogonal ≠ ⊤ := by
  intro h
  have hm : y ∈ (Submodule.span ℂ ({y} : Set H)).orthogonal := by
    rw [h]
    exact Submodule.mem_top
  have h0 : inner ℂ y y = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hm
  exact hy ((inner_self_eq_zero (𝕜 := ℂ)).1 h0)

theorem main : Hypothesis → Result := by
  intro hyp H _ _ _ _ T hU x
  obtain ⟨U, hUo, ⟨u, hu⟩, hUc⟩ := hU
  constructor
  · intro hx y c hy hyc h0
    exact perp_ne_top y hy (eq_top_of_cyclic hx _ (Submodule.isClosed_orthogonal _)
      (perp_inv T y c hyc) (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h0))
  · intro h
    by_contra hx
    obtain ⟨y, c, hy0, hyc, hyx⟩ := exists_eigen hyp T U hUo u hu hUc x hx
    exact h y c hy0 hyc hyx

theorem reverse : Result → Hypothesis := by
  intro hR H _ _ _ _ hinf T
  by_contra hno
  have hbt : (⊥ : Submodule ℂ H) ≠ ⊤ := by
    intro h
    apply hinf
    refine Module.finite_def.2 ?_
    rw [← h]
    exact Submodule.fg_bot
  have hcyc : ∀ x : H, x ≠ 0 → IsCyclicVec T x := by
    intro x hx0
    by_contra hx
    apply hno
    refine ⟨(orbSpan T x).topologicalClosure, Submodule.isClosed_topologicalClosure _, ?_,
      closure_ne_top hx, closure_inv T _ (orbSpan_inv T x)⟩
    intro h
    have hm : x ∈ (orbSpan T x).topologicalClosure :=
      Submodule.le_topologicalClosure _ (self_mem_orbSpan T x)
    rw [h] at hm
    exact hx0 ((Submodule.mem_bot ℂ).1 hm)
  have h0 : ¬ IsCyclicVec T (0 : H) := by
    intro h
    refine hbt (eq_top_of_cyclic h ⊥ ?_ ?_ (Submodule.zero_mem _))
    · first
      | exact Submodule.closed_of_finiteDimensional _
      | simp
    · intro v hv
      have hv0 : v = 0 := (Submodule.mem_bot ℂ).1 hv
      rw [hv0, map_zero]
      exact Submodule.zero_mem _
  obtain ⟨z, _, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbt.symm
  have hopen : ∃ U : Set H, IsOpen U ∧ U.Nonempty ∧ ∀ u ∈ U, IsCyclicVec T u :=
    ⟨{(0 : H)}ᶜ, isOpen_compl_singleton, ⟨z, by simpa using hz⟩,
      fun u hu => hcyc u (by simpa using hu)⟩
  apply h0
  refine (hR H T hopen 0).2 ?_
  intro y c hy hyc _
  apply hno
  refine ⟨(Submodule.span ℂ ({y} : Set H)).orthogonal, Submodule.isClosed_orthogonal _, ?_,
    perp_ne_top y hy, perp_inv T y c hyc⟩
  intro h
  have htop : Submodule.span ℂ ({y} : Set H) = ⊤ := Submodule.orthogonal_eq_bot_iff.1 h
  apply hinf
  refine Module.finite_def.2 ?_
  rw [← htop]
  exact Submodule.fg_span_singleton y
