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

/-- The Möbius function has mean zero along every residue class:
for `q ≥ 1` and any `a`, `(1/N) ∑_{n < N, n ≡ a mod q} μ(n) → 0`. -/
def Result : Prop :=
  ∀ (q a : ℕ), 0 < q →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ (range N).filter (fun n => n % q = a), ((ArithmeticFunction.moebius n : ℤ) : ℝ))
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

lemma ereal_limsup_div_le_zero (a : ℕ → EReal) (b : EReal) (hb : b ≠ ⊤)
    (h : ∀ n, a n ≤ b) : limsup (fun n : ℕ => a n / (n : EReal)) atTop ≤ 0 := by
  have hbr : b ≤ ((b.toReal : ℝ) : EReal) := EReal.le_coe_toReal hb
  have hlim : Tendsto (fun n : ℕ => ((b.toReal / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 ((0 : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 (tendsto_const_div_atTop_nhds_zero_nat _)
  have hle : ∀ n : ℕ, a n / (n : EReal) ≤ ((b.toReal / (n : ℝ) : ℝ) : EReal) := by
    intro n
    have h1 : a n ≤ ((b.toReal : ℝ) : EReal) := (h n).trans hbr
    have hn : (0 : EReal) ≤ (n : EReal) := by positivity
    have h2 : ((b.toReal / (n : ℝ) : ℝ) : EReal)
        = ((b.toReal : ℝ) : EReal) / (n : EReal) := by norm_cast
    rw [h2]
    exact EReal.div_le_div_right_of_nonneg hn h1
  calc limsup (fun n : ℕ => a n / (n : EReal)) atTop
      ≤ limsup (fun n : ℕ => ((b.toReal / (n : ℝ) : ℝ) : EReal)) atTop :=
        limsup_le_limsup (Filter.Eventually.of_forall hle)
    _ = 0 := hlim.limsup_eq.trans EReal.coe_zero

/-- Every self-map of a finite metric space has zero topological entropy. -/
lemma coverEntropy_finite_eq_zero {X : Type} [MetricSpace X] [Finite X] [Nonempty X]
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  cases nonempty_fintype X
  apply le_antisymm
  · unfold Dynamics.coverEntropy
    refine iSup₂_le fun U hU => ?_
    have hcov : ∀ n : ℕ, Dynamics.coverMincard T Set.univ U n ≤ (Fintype.card X : ENat) := by
      intro n
      have hc : Dynamics.IsDynCoverOf T Set.univ U n ((Finset.univ : Finset X) : Set X) := by
        unfold Dynamics.IsDynCoverOf
        intro x _
        have hk : ∀ k < n, (T^[k] x, T^[k] x) ∈ U := fun k _ => refl_mem_uniformity hU
        have hmem : (x, x) ∈ Dynamics.dynEntourage T U n := by
          first
            | exact Dynamics.mem_dynEntourage.2 hk
            | (simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage]
               intro k hk'
               simpa [Prod.map_iterate] using hk k hk')
        first
          | exact ⟨x, Finset.mem_coe.2 (Finset.mem_univ x), hmem⟩
          | exact Set.mem_iUnion₂.2 ⟨x, Finset.mem_coe.2 (Finset.mem_univ x), hmem⟩
          | exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ x)) hmem
      have := hc.coverMincard_le_card
      simpa using this
    unfold Dynamics.coverEntropyEntourage
    refine ereal_limsup_div_le_zero
      (fun n : ℕ => ENNReal.log (Dynamics.coverMincard T Set.univ U n))
      (ENNReal.log ((Fintype.card X : ENat) : ENNReal)) ?_ ?_
    · first
        | (rw [Ne, ENNReal.log_eq_top_iff]; simp)
        | (rw [Ne, ENNReal.log_eq_top_iff]; exact ENNReal.natCast_ne_top _)
        | simp
    · intro n
      first
        | exact ENNReal.log_monotone (ENat.toENNReal_le.2 (hcov n))
        | exact ENNReal.log_le_log_iff.2 (ENat.toENNReal_le.2 (hcov n))
        | exact ENNReal.log_monotone (by exact_mod_cast hcov n)
        | exact ENNReal.log_monotone (ENat.toENNReal_mono (hcov n))
  · first
      | exact Dynamics.coverEntropy_nonneg T Set.univ_nonempty
      | exact (Dynamics.coverEntropyEntourage_nonneg T Set.univ_nonempty Set.univ).trans
          (le_iSup₂ (f := fun U (_ : U ∈ uniformity X) =>
            Dynamics.coverEntropyEntourage T Set.univ U) Set.univ Filter.univ_mem)

lemma periodic_mod {c : ℕ → ℝ} {q : ℕ} (hc : ∀ n, c (n + q) = c n) (n : ℕ) :
    c (n % q) = c n := by
  have h : ∀ k r, c (r + q * k) = c r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih => intro r; rw [mul_add_one, ← add_assoc, hc, ih]
  have := h (n / q) (n % q)
  rw [Nat.mod_add_div] at this
  exact this.symm

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro q a hq
  have hfin : Finite ↥(Set.Iio q) := (Set.finite_Iio q).to_subtype
  let T : ↥(Set.Iio q) → ↥(Set.Iio q) :=
    fun i => ⟨(i.val + 1) % q, Set.mem_Iio.2 (Nat.mod_lt _ hq)⟩
  let x0 : ↥(Set.Iio q) := ⟨0, Set.mem_Iio.2 hq⟩
  let c : ℕ → ℝ := fun n => if n % q = a then 1 else 0
  let f : ↥(Set.Iio q) → ℝ := fun i => c i.val
  have hne : Nonempty ↥(Set.Iio q) := ⟨x0⟩
  have hT : Continuous T := continuous_of_discreteTopology
  have hf : Continuous f := continuous_of_discreteTopology
  have hent : Dynamics.coverEntropy T Set.univ = 0 := coverEntropy_finite_eq_zero T
  have horbit : ∀ n : ℕ, (T^[n] x0).val = n % q := by
    intro n
    induction n with
    | zero => simp [x0]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      show ((T^[n] x0).val + 1) % q = (n + 1) % q
      rw [ih]
      exact Nat.mod_add_mod n q 1
  have hc : ∀ n, c (n + q) = c n := by
    intro n
    simp [c, Nat.add_mod_right]
  have hval : ∀ n : ℕ, f (T^[n] x0) = c n := by
    intro n
    show c (T^[n] x0).val = c n
    rw [horbit, periodic_mod hc]
  have key := H ↥(Set.Iio q) T hT hent f hf x0
  have hfun : ∀ N : ℕ,
      (1 / (N : ℝ)) * ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x0)
      = (1 / (N : ℝ)) * ∑ n ∈ (range N).filter (fun n => n % q = a),
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
    intro N
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [hval n]
    simp only [c]
    split_ifs <;> simp
  exact key.congr hfun
