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

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence. -/
def Result : Prop :=
  ∀ (q : ℕ) (a : ℕ → ℝ), 0 < q → Function.Periodic a q →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

lemma coverEntropy_singleton_nonpos {X : Type} [MetricSpace X] (T : X → X) (x : X) :
    Dynamics.coverEntropy T {x} ≤ 0 := by
  unfold Dynamics.coverEntropy
  refine iSup₂_le fun U hU => ?_
  unfold Dynamics.coverEntropyEntourage
  have hpt : ∀ n : ℕ,
      ENNReal.log (Dynamics.coverMincard T {x} U n : ENNReal) / (n : EReal) ≤ 0 := by
    intro n
    have hxx : (x, x) ∈ Dynamics.dynEntourage T U n := by
      first
        | (rw [Dynamics.mem_dynEntourage]
           intro k _
           exact refl_mem_uniformity hU)
        | (simp only [Dynamics.dynEntourage, Set.mem_iInter]
           intro k _
           simp only [Set.mem_preimage, Prod.map_iterate, Prod.map_apply]
           exact refl_mem_uniformity hU)
    have hmem : x ∈ (({x} : Finset X) : Set X) :=
      Finset.mem_coe.mpr (Finset.mem_singleton_self x)
    have hc : Dynamics.IsDynCoverOf T {x} U n (({x} : Finset X) : Set X) := by
      unfold Dynamics.IsDynCoverOf
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      first
        | exact ⟨x, hmem, hxx⟩
        | exact Set.mem_iUnion₂.mpr ⟨x, hmem, hxx⟩
        | exact Set.mem_iUnion₂.mpr ⟨x, hmem, (hxx : _)⟩
    have h1 : Dynamics.coverMincard T {x} U n ≤ 1 := by
      have := hc.coverMincard_le_card
      rwa [Finset.card_singleton, Nat.cast_one] at this
    have hle : (Dynamics.coverMincard T {x} U n : ENNReal) ≤ 1 := by
      first
        | exact_mod_cast h1
        | exact (ENat.toENNReal_le.mpr h1).trans_eq ENat.toENNReal_one
        | simpa using h1
    have h2 : ENNReal.log (Dynamics.coverMincard T {x} U n : ENNReal) ≤ 0 := by
      rw [← ENNReal.log_one]
      first
        | exact ENNReal.log_monotone hle
        | exact ENNReal.log_le_log hle
    have h0 : (0 : EReal) ≤ (n : EReal) := by
      first
        | exact_mod_cast Nat.zero_le n
        | positivity
        | simp
    calc ENNReal.log (Dynamics.coverMincard T {x} U n : ENNReal) / (n : EReal)
        ≤ (0 : EReal) / (n : EReal) := by
          first
            | exact EReal.div_le_div_right_of_nonneg h0 h2
            | exact EReal.monotone_div_right_of_nonneg h0 h2
      _ = 0 := by
          first
            | exact EReal.zero_div
            | simp
  first
    | exact Filter.limsup_le_of_le (h := Filter.Eventually.of_forall hpt)
    | exact le_trans Filter.limsup_le_iSup (iSup_le hpt)

lemma coverEntropy_finset_nonpos {X : Type} [MetricSpace X] (T : X → X) (s : Finset X) :
    Dynamics.coverEntropy T (s : Set X) ≤ 0 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.coe_empty, Dynamics.coverEntropy_empty]
    exact bot_le
  · intro a s _ ih
    rw [Finset.coe_insert, Set.insert_eq, Dynamics.coverEntropy_union]
    exact max_le (coverEntropy_singleton_nonpos T a) ih

lemma coverEntropy_finite_eq_zero {X : Type} [MetricSpace X] [Finite X] [Nonempty X]
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  apply le_antisymm
  · have h := coverEntropy_finset_nonpos T (Set.finite_univ (α := X)).toFinset
    rwa [Set.Finite.coe_toFinset] at h
  · have h0 : (0 : EReal) ≤ Dynamics.coverEntropyInf T Set.univ := by
      unfold Dynamics.coverEntropyInf
      refine le_iSup₂_of_le Set.univ Filter.univ_mem ?_
      rw [Dynamics.coverEntropyInfEntourage_univ T Set.univ_nonempty]
    exact h0.trans (Dynamics.coverEntropyInf_le_coverEntropy T Set.univ)

/-- The rotation `m ↦ m + 1 mod (k+1)` on `{0, …, k}`. -/
def rot (k : ℕ) (m : {m : ℕ // m < k + 1}) : {m : ℕ // m < k + 1} :=
  ⟨(m.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

/-- The starting point `0`. -/
def pt0 (k : ℕ) : {m : ℕ // m < k + 1} := ⟨0, Nat.succ_pos k⟩

lemma rot_iter_val (k n : ℕ) : ((rot k)^[n] (pt0 k)).val = n % (k + 1) := by
  induction n with
  | zero =>
    show (0 : ℕ) = 0 % (k + 1)
    exact (Nat.zero_mod _).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show (((rot k)^[n] (pt0 k)).val + 1) % (k + 1) = (n + 1) % (k + 1)
    rw [ih]
    exact Nat.mod_add_mod n (k + 1) 1

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro q a hq ha
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  haveI hfin : Finite {m : ℕ // m < k + 1} :=
    Finite.of_equiv (Fin (k + 1))
      ⟨fun i => ⟨i.val, i.isLt⟩, fun m => ⟨m.val, m.prop⟩,
        fun _ => rfl, fun _ => rfl⟩
  haveI : CompactSpace {m : ℕ // m < k + 1} := Finite.compactSpace
  haveI : Nonempty {m : ℕ // m < k + 1} := ⟨pt0 k⟩
  have hT : Continuous (rot k) := continuous_of_discreteTopology
  have hf : Continuous (fun m : {m : ℕ // m < k + 1} => a m.val) :=
    continuous_of_discreteTopology
  have hE := coverEntropy_finite_eq_zero (rot k)
  have key := H {m : ℕ // m < k + 1} (rot k) hT hE
    (fun m => a m.val) hf (pt0 k)
  refine Filter.Tendsto.congr (fun N => ?_) key
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  try dsimp only
  rw [rot_iter_val k n, ha.map_mod_nat]
