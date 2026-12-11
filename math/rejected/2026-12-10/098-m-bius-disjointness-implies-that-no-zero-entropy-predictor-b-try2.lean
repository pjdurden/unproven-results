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

/-- No deterministic (zero-entropy) predictor of the Möbius function has asymptotic
mean-square error below the Pythagorean bound `avg μ² + avg a²`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        (1 / (N : ℝ)) * ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2
          + (1 / (N : ℝ)) * ∑ n ∈ range N, (f (T^[n] x)) ^ 2 - ε
          ≤ (1 / (N : ℝ)) *
              ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2

-- @@ Proof
open Filter Topology Finset

lemma avg_sq_expand (N : ℕ) (m a : ℕ → ℝ) :
    (1 / (N : ℝ)) * ∑ n ∈ range N, (m n - a n) ^ 2
      = (1 / (N : ℝ)) * ∑ n ∈ range N, (m n) ^ 2
        + (1 / (N : ℝ)) * ∑ n ∈ range N, (a n) ^ 2
        - 2 * ((1 / (N : ℝ)) * ∑ n ∈ range N, m n * a n) := by
  have h1 : ∑ n ∈ range N, (m n - a n) ^ 2
      = ∑ n ∈ range N, (m n) ^ 2 + ∑ n ∈ range N, (a n) ^ 2
        - 2 * ∑ n ∈ range N, m n * a n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [h1]
  ring

theorem main : Hypothesis → Result := by
  intro H X _ _ T hT hE f hf x ε hε
  have h := H X T hT hE f hf x
  have hev := h.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hev] with N hN
  have key := avg_sq_expand N (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ))
    (fun n => f (T^[n] x))
  beta_reduce at key
  linarith [key, hN]
