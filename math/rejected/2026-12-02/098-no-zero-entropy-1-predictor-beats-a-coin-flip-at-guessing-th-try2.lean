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

/-- Number of `n < N` at which the guess `b n` equals `μ n`. -/
def agreeCount (b : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((range N).filter (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) = b n)).card

/-- Number of squarefree `n < N`, i.e. those with `μ n ≠ 0`. -/
def squarefreeCount (N : ℕ) : ℕ :=
  ((range N).filter (fun n => ArithmeticFunction.moebius n ≠ 0)).card

/-- Any ±1-valued predictor produced by a zero-entropy topological dynamical system
guesses the sign of `μ(n)` correctly on exactly half of the squarefree `n < N`, up to `o(N)`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → (∀ y, f y = 1 ∨ f y = -1) → ∀ x : X,
      Tendsto
        (fun N : ℕ => ((agreeCount (fun n => f (T^[n] x)) N : ℝ)
            - (squarefreeCount N : ℝ) / 2) / (N : ℝ))
        atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

lemma moebius_cases (n : ℕ) :
    ArithmeticFunction.moebius n = -1 ∨ ArithmeticFunction.moebius n = 0 ∨
      ArithmeticFunction.moebius n = 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h1 | h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1
  · exact Or.inr (Or.inl (ArithmeticFunction.moebius_eq_zero_of_not_squarefree h))

lemma agree_eq (b : ℕ → ℝ) (hb : ∀ n, b n = 1 ∨ b n = -1) (N : ℕ) :
    (agreeCount b N : ℝ) - (squarefreeCount N : ℝ) / 2
      = (1/2) * ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * b n := by
  unfold agreeCount squarefreeCount
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rcases moebius_cases n with h | h | h <;> rcases hb n with hb' | hb' <;>
    norm_num [h, hb']

theorem main : Hypothesis → Result := by
  intro hH X _ _ T hT hE f hf hpm x
  have h := hH X T hT hE f hf x
  have h2 := h.const_mul (1/2 : ℝ)
  rw [mul_zero] at h2
  refine h2.congr' (Eventually.of_forall (fun N => ?_))
  show (1/2 : ℝ) * ((1 / (N:ℝ)) *
      ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))
    = ((agreeCount (fun n => f (T^[n] x)) N : ℝ) - (squarefreeCount N : ℝ) / 2) / (N : ℝ)
  rw [agree_eq (fun n => f (T^[n] x)) (fun n => hpm _) N]
  ring
