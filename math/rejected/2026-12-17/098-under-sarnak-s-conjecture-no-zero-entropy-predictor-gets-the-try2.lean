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

/-- No zero-entropy `{-1,0,1}`-valued predictor guesses the Möbius sign correctly on more
than half of the squarefree integers below `N`, up to `εN`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → (∀ y, f y = -1 ∨ f y = 0 ∨ f y = 1) →
    ∀ x : X, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        (((range N).filter (fun n => ArithmeticFunction.moebius n ≠ 0 ∧
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) = f (T^[n] x))).card : ℝ)
          ≤ (((range N).filter (fun n => ArithmeticFunction.moebius n ≠ 0)).card : ℝ) / 2
            + ε * N

-- @@ Proof
open Filter Topology Finset

lemma pt (k : ℤ) (a : ℝ) (hk : -1 ≤ k ∧ k ≤ 1) (ha : a = -1 ∨ a = 0 ∨ a = 1) :
    (if k ≠ 0 ∧ (k : ℝ) = a then (1 : ℝ) else 0)
      ≤ (if k ≠ 0 then (1 : ℝ) else 0) / 2 + 1 / 2 * ((k : ℝ) * a) := by
  obtain ⟨h1, h2⟩ := hk
  have hk3 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk3 with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> norm_num

theorem main : Hypothesis → Result := by
  intro H X _ _ T hT h0 f hf hval x ε hε
  have h := H X T hT h0 f hf x
  have hev := h.eventually (Iio_mem_nhds (show (0:ℝ) < 2 * ε by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN' : (1 / (N:ℝ)) * ∑ n ∈ range N,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x) < 2 * ε := hN
  have hS : ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)
      < 2 * ε * N := by
    have e : ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)
        = (N:ℝ) * ((1 / (N:ℝ)) * ∑ n ∈ range N,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)) := by
      field_simp
    rw [e]
    nlinarith
  have key :
      (((range N).filter (fun n => ArithmeticFunction.moebius n ≠ 0 ∧
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) = f (T^[n] x))).card : ℝ)
        ≤ (((range N).filter (fun n => ArithmeticFunction.moebius n ≠ 0)).card : ℝ) / 2
          + 1 / 2 * ∑ n ∈ range N,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x) := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    exact pt _ _ (abs_le.mp ArithmeticFunction.abs_moebius_le_one) (hval _)
  linarith
