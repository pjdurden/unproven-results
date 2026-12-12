-- @@ Hyp
open Filter Topology Finset

/-- Sarnak's Möbius disjointness conjecture: for every topological dynamical system
`(X, T)` with `X` a compact metric space, `T` continuous and of zero topological entropy,
every continuous observable `f : X → ℝ` and every starting point `x`, the Möbius function
is asymptotically orthogonal to the sequence `n ↦ f (T^[n] x)`:
`(1/N) ∑_{n < N} μ(n) f(Tⁿ x) → 0`.
(Real-valued `f` is equivalent to complex-valued `f`, by taking real and imaginary parts.) -/
def Hypothesis : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      Tendsto
        (fun N : ℕ => (1 / (N : ℝ)) *
          ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))
        atTop (𝓝 0)

-- @@ Stmt
open Filter Topology Finset

/-- The Möbius function is orthogonal (in Cesàro mean) to every periodic real sequence. -/
def Result : Prop :=
  ∀ (q : ℕ) (a : ℕ → ℝ), 0 < q → Function.Periodic a q →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

theorem limsup_log_div_le_zero (u : ℕ → ENNReal) (c : ENNReal) (hc : c ≠ ⊤)
    (hu : ∀ n, u n ≤ c) :
    Filter.limsup (fun n : ℕ => ENNReal.log (u n) / (n : EReal)) atTop ≤ 0 := by
  have hne : ENNReal.log c ≠ ⊤ := fun h => hc (ENNReal.log_eq_top_iff.1 h)
  obtain ⟨L, hcL⟩ : ∃ L : ℝ, ENNReal.log c ≤ (L : EReal) :=
    ⟨_, EReal.le_coe_toReal hne⟩
  have hL : ∀ n, ENNReal.log (u n) ≤ (L : EReal) := by
    intro n
    have hmono : ENNReal.log (u n) ≤ ENNReal.log c := ENNReal.log_monotone (hu n)
    exact hmono.trans hcL
  have hv : Tendsto (fun n : ℕ => ((L / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat L
    have h2 : Tendsto (fun n : ℕ => ((L / (n : ℝ) : ℝ) : EReal)) atTop
        (𝓝 ((0 : ℝ) : EReal)) := EReal.tendsto_coe.2 h
    simpa using h2
  have hle : (fun n : ℕ => ENNReal.log (u n) / (n : EReal)) ≤ᶠ[atTop]
      (fun n : ℕ => ((L / (n : ℝ) : ℝ) : EReal)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn0 : (0 : EReal) ≤ (n : EReal) := by exact_mod_cast Nat.zero_le n
    have heq : ((L / (n : ℝ) : ℝ) : EReal) = (L : EReal) / (n : EReal) := by
      rw [EReal.coe_div]; rfl
    rw [heq]
    exact EReal.div_le_div_right_of_nonneg hn0 (hL n)
  calc Filter.limsup (fun n : ℕ => ENNReal.log (u n) / (n : EReal)) atTop
      ≤ Filter.limsup (fun n : ℕ => ((L / (n : ℝ) : ℝ) : EReal)) atTop :=
        Filter.limsup_le_limsup hle
    _ = 0 := hv.limsup_eq

theorem mincard_le {X : Type} [UniformSpace X] [Fintype X] (T : X → X)
    (U : Set (X × X)) (hU : U ∈ uniformity X) (n : ℕ) :
    Dynamics.coverMincard T Set.univ U n ≤ ((Fintype.card X : ℕ) : ℕ∞) := by
  have hcov : Dynamics.IsDynCoverOf T Set.univ U n ((Finset.univ : Finset X) : Set X) := by
    unfold Dynamics.IsDynCoverOf
    intro y _
    have hy : (y, y) ∈ Dynamics.dynEntourage T U n :=
      Dynamics.mem_dynEntourage.2 (fun k _ => refl_mem_uniformity hU)
    exact ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), hy⟩
  have h1 : Dynamics.coverMincard T Set.univ U n ≤ ((Finset.univ : Finset X).card : ℕ∞) :=
    hcov.coverMincard_le_card
  rw [Finset.card_univ] at h1
  exact h1

theorem entourage_le_zero {X : Type} [UniformSpace X] [Fintype X] (T : X → X)
    (U : Set (X × X)) (hU : U ∈ uniformity X) :
    Dynamics.coverEntropyEntourage T Set.univ U ≤ 0 := by
  have hc : (((Fintype.card X : ℕ) : ℕ∞) : ENNReal) ≠ ⊤ := by simp
  have hu : ∀ n, ((Dynamics.coverMincard T Set.univ U n : ℕ∞) : ENNReal) ≤
      (((Fintype.card X : ℕ) : ℕ∞) : ENNReal) := by
    intro n
    exact ENat.toENNReal_le.2 (mincard_le T U hU n)
  exact limsup_log_div_le_zero
    (fun n => ((Dynamics.coverMincard T Set.univ U n : ℕ∞) : ENNReal)) _ hc hu

theorem coverEntropy_finite_eq_zero {X : Type} [MetricSpace X] [Fintype X] [Nonempty X]
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  apply le_antisymm
  · exact iSup₂_le (fun U hU => entourage_le_zero T U hU)
  · exact Dynamics.coverEntropy_nonneg T Set.univ_nonempty

/-- The cyclic set `{0, ..., k}` as a subspace of `ℕ`. -/
abbrev Cyc (k : ℕ) : Type := {m : ℕ // m ∈ Finset.range (k + 1)}

/-- Rotation by one step on `{0, ..., k}`. -/
def rot (k : ℕ) (i : Cyc k) : Cyc k :=
  ⟨(i.1 + 1) % (k + 1), Finset.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos k))⟩

/-- The starting point `0`. -/
def cz (k : ℕ) : Cyc k := ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩

theorem rot_iterate (k n : ℕ) : ((rot k)^[n] (cz k)).1 = n % (k + 1) := by
  induction n with
  | zero => simp [cz]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    show (((rot k)^[m] (cz k)).1 + 1) % (k + 1) = (m + 1) % (k + 1)
    rw [ih, Nat.mod_add_mod]

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  unfold Result
  intro q a hq ha
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hne : Nonempty (Cyc k) := ⟨cz k⟩
  have hcpt : CompactSpace (Cyc k) := by
    first
    | infer_instance
    | exact ⟨Set.finite_univ.isCompact⟩
  have hT : Continuous (rot k) := continuous_of_discreteTopology
  have hf : Continuous (fun i : Cyc k => a i.1) := continuous_of_discreteTopology
  have hE : Dynamics.coverEntropy (rot k) Set.univ = 0 := coverEntropy_finite_eq_zero (rot k)
  have key := h (Cyc k) (rot k) hT hE (fun i => a i.1) hf (cz k)
  have hseq : ∀ n : ℕ, a ((rot k)^[n] (cz k)).1 = a n := by
    intro n
    rw [rot_iterate k n]
    exact ha.map_mod_nat n
  refine Tendsto.congr (fun N => ?_) key
  first
  | simp only [hseq]
  | exact congrArg (fun s => (1 / (N : ℝ)) * s)
      (Finset.sum_congr rfl (fun n _ =>
        congrArg (fun t => ((ArithmeticFunction.moebius n : ℤ) : ℝ) * t) (hseq n)))
