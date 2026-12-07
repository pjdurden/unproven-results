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
open Filter Topology

/-- No zero-entropy forecast of the Möbius function beats the zero forecast in mean absolute
error: the zero forecast has error exactly `#{n < N squarefree}/N`, and every forecast
`n ↦ f (T^[n] x)` coming from a zero-entropy topological dynamical system has error at least
that, up to any `ε > 0`, for all large `N`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X, ∀ ε > (0 : ℝ),
      ∀ᶠ N : ℕ in atTop,
        (((Finset.range N).filter Squarefree).card : ℝ) / (N : ℝ) ≤
          (1 / (N : ℝ)) *
            ∑ n ∈ Finset.range N, |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| + ε

-- @@ Proof
open Filter Topology

lemma unit_le_err (m a : ℝ) (hm : |m| = 1) : 1 ≤ |m - a| + m * a := by
  have hmm : m * m = 1 := by
    have h := abs_mul_abs_self m
    rw [hm] at h
    linarith
  have h1 : m * (m - a) ≤ |m - a| := by
    calc m * (m - a) ≤ |m * (m - a)| := le_abs_self _
      _ = |m - a| := by rw [abs_mul, hm, one_mul]
  have e : m * (m - a) = m * m - m * a := by ring
  rw [e, hmm] at h1
  linarith

lemma sqfree_ind_le (n : ℕ) (a : ℝ) :
    (if Squarefree n then (1 : ℝ) else 0) ≤
      |((ArithmeticFunction.moebius n : ℤ) : ℝ) - a| +
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a := by
  by_cases hn : Squarefree n
  · rw [if_pos hn]
    apply unit_le_err
    rw [ArithmeticFunction.moebius_apply_of_squarefree hn]
    push_cast
    simp [abs_pow]
  · rw [if_neg hn, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
    simp

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  unfold Result
  intro X _ _ T hT h0 f hf x ε hε
  have h := hH X T hT h0 f hf x
  have h2 := (tendsto_order.1 h).2 ε hε
  filter_upwards [h2, eventually_gt_atTop 0] with N hN hNpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hcard : (((Finset.range N).filter Squarefree).card : ℝ) =
      ∑ n ∈ Finset.range N, (if Squarefree n then (1 : ℝ) else 0) := by
    first
      | (rw [Finset.sum_boole])
      | simp [Finset.sum_ite]
  have hsum : ∑ n ∈ Finset.range N, (if Squarefree n then (1 : ℝ) else 0) ≤
      ∑ n ∈ Finset.range N, |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| +
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun n _ => sqfree_ind_le n _)
  have hdiv : (∑ n ∈ Finset.range N, (if Squarefree n then (1 : ℝ) else 0)) / (N : ℝ) ≤
      (1 / (N : ℝ)) *
          ∑ n ∈ Finset.range N, |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| +
        (1 / (N : ℝ)) *
          ∑ n ∈ Finset.range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x) := by
    rw [← mul_add, one_div, ← div_eq_inv_mul]
    first
      | exact div_le_div_of_nonneg_right hsum hNr.le
      | gcongr
  rw [hcard]
  linarith
