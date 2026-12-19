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

/-- Logarithmically averaged Möbius disjointness: for every zero-entropy topological
dynamical system, every continuous observable and every starting point, the averages of
`μ(n) f(Tⁿ x)` with weights `1/(n+1)`, normalized by the harmonic sums, tend to zero. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      Tendsto
        (fun N : ℕ =>
          (∑ n ∈ range N, (1 / ((n : ℝ) + 1)) *
              (((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))) /
            ∑ n ∈ range N, (1 / ((n : ℝ) + 1)))
        atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

theorem wild_abs_add (x y : ℝ) : |x + y| ≤ |x| + |y| :=
  abs_le.2 ⟨by linarith [neg_abs_le x, neg_abs_le y],
    by linarith [le_abs_self x, le_abs_self y]⟩

theorem wild_abel_sum (w a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, w n * a n =
      w N * (∑ n ∈ range N, a n) +
        ∑ n ∈ range N, (w n - w (n + 1)) * (∑ k ∈ range (n + 1), a k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∑ n ∈ range (N + 1), w n * a n = ∑ n ∈ range N, w n * a n + w N * a N :=
      Finset.sum_range_succ _ _
    have h2 : ∑ n ∈ range (N + 1), a n = ∑ n ∈ range N, a n + a N :=
      Finset.sum_range_succ _ _
    have h3 : ∑ n ∈ range (N + 1), (w n - w (n + 1)) * (∑ k ∈ range (n + 1), a k) =
        ∑ n ∈ range N, (w n - w (n + 1)) * (∑ k ∈ range (n + 1), a k) +
          (w N - w (N + 1)) * (∑ k ∈ range (N + 1), a k) :=
      Finset.sum_range_succ _ _
    rw [h1, h3, ih, h2]
    ring

theorem wild_weight_identity (w : ℕ → ℝ) (δ C : ℝ) (N : ℕ) :
    w N * (δ * N + C) + ∑ n ∈ range N, (w n - w (n + 1)) * (δ * ((n : ℝ) + 1) + C) =
      δ * ∑ n ∈ range N, w n + C * w 0 := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, Finset.sum_range_zero]
    ring
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem wild_weighted (a w : ℕ → ℝ) (B : ℝ) (hB : ∀ n, |a n| ≤ B)
    (hA : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ range N, a n) atTop (𝓝 0))
    (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n)
    (hW : Tendsto (fun N : ℕ => ∑ n ∈ range N, w n) atTop atTop) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, w n * a n) / ∑ n ∈ range N, w n)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.1 hA (ε / 2) hδ
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hAbd : ∀ n : ℕ, |∑ k ∈ range n, a k| ≤ ε / 2 * n + (n0 : ℝ) * B := by
    intro n
    by_cases hn : n < n0
    · have h1 : |∑ k ∈ range n, a k| ≤ ∑ k ∈ range n, |a k| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ k ∈ range n, |a k| ≤ ∑ k ∈ range n, B :=
        Finset.sum_le_sum (fun k _ => hB k)
      have h3 : ∑ k ∈ range n, B = (n : ℝ) * B := by simp
      have h4 : (n : ℝ) * B ≤ (n0 : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hB0
      have h5 : 0 ≤ ε / 2 * (n : ℝ) := by positivity
      linarith
    · push_neg at hn
      have h := hn0 n hn
      simp only [Real.dist_eq, sub_zero] at h
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have hs : ∑ k ∈ range 0, a k = 0 := Finset.sum_range_zero _
        rw [hs, abs_zero]
        have h7 : 0 ≤ (n0 : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        have h8 : (0 : ℝ) ≤ ε / 2 * ((0 : ℕ) : ℝ) := by simp
        linarith
      · have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
        have hrw : |∑ k ∈ range n, a k| =
            (n : ℝ) * |1 / (n : ℝ) * ∑ k ∈ range n, a k| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ)), ← mul_assoc,
            mul_one_div_cancel hnr.ne', one_mul]
        have h6 := mul_le_mul_of_nonneg_left h.le hnr.le
        have h7 : 0 ≤ (n0 : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        rw [hrw]
        linarith
  have hmain : ∀ N : ℕ, |∑ n ∈ range N, w n * a n| ≤
      ε / 2 * ∑ n ∈ range N, w n + (n0 : ℝ) * B * w 0 := by
    intro N
    rw [wild_abel_sum w a N, ← wild_weight_identity w (ε / 2) ((n0 : ℝ) * B) N]
    refine (wild_abs_add _ _).trans ?_
    apply add_le_add
    · rw [abs_mul, abs_of_nonneg (hw0 N)]
      exact mul_le_mul_of_nonneg_left (hAbd N) (hw0 N)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro n _
      have hd : 0 ≤ w n - w (n + 1) := sub_nonneg.2 (hw (Nat.le_succ n))
      rw [abs_mul, abs_of_nonneg hd]
      refine mul_le_mul_of_nonneg_left ?_ hd
      have := hAbd (n + 1)
      push_cast at this
      exact this
  have hK0 : 0 ≤ (n0 : ℝ) * B * w 0 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (hw0 0)
  have hK : Tendsto (fun N : ℕ => ((n0 : ℝ) * B * w 0) / ∑ n ∈ range N, w n)
      atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hW
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hK (ε / 2) hδ
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (hW.eventually_gt_atTop 0)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have hWpos : 0 < ∑ n ∈ range N, w n := hN2 N (le_of_max_le_right hN)
  have hk := hN1 N (le_of_max_le_left hN)
  simp only [Real.dist_eq, sub_zero] at hk ⊢
  rw [abs_of_nonneg (div_nonneg hK0 hWpos.le)] at hk
  rw [abs_div, abs_of_pos hWpos, div_lt_iff₀ hWpos]
  have hk' : (n0 : ℝ) * B * w 0 < ε / 2 * ∑ n ∈ range N, w n :=
    (div_lt_iff₀ hWpos).1 hk
  have hm := hmain N
  linarith

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro X _ _ T hT h0 f hf x
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hB : ∀ n : ℕ, |((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)| ≤ M := by
    intro n
    have hμ : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hfx : |f (T^[n] x)| ≤ M := by
      have := hM (T^[n] x) (Set.mem_univ _)
      rwa [Real.norm_eq_abs] at this
    rw [abs_mul]
    calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * |f (T^[n] x)| ≤ 1 * M :=
          mul_le_mul hμ hfx (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hanti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    show 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1)
    apply one_div_le_one_div_of_le
    · positivity
    · have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
  have hnn : ∀ n : ℕ, 0 ≤ (fun n : ℕ => 1 / ((n : ℝ) + 1)) n := by
    intro n
    show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)
    positivity
  have hW : Tendsto (fun N : ℕ => ∑ n ∈ range N, (fun n : ℕ => 1 / ((n : ℝ) + 1)) n)
      atTop atTop := by
    simpa using Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact wild_weighted (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) M hB (H X T hT h0 f hf x) hanti hnn hW
