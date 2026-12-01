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

/-- No continuous observable of a zero-entropy compact metric system predicts the Möbius
function asymptotically better, in mean square, than the constant predictor `0`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        (1 / (N : ℝ)) * ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 - ε ≤
        (1 / (N : ℝ)) * ∑ n ∈ range N,
          (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2

-- @@ Proof
open Filter Topology Finset

lemma sq_expand1 (N : ℕ) (a b : ℕ → ℝ) :
    ∑ n ∈ range N, (a n - b n) ^ 2
      = ∑ n ∈ range N, (a n) ^ 2 - 2 * ∑ n ∈ range N, a n * b n
        + ∑ n ∈ range N, (b n) ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

lemma sq_expand' (N : ℕ) (t : ℝ) (a b : ℕ → ℝ) :
    ∑ n ∈ range N, (a n - t * b n) ^ 2
      = ∑ n ∈ range N, (a n) ^ 2 - 2 * t * ∑ n ∈ range N, a n * b n
        + t ^ 2 * ∑ n ∈ range N, (b n) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

lemma pred_alg (c A B C D ε : ℝ) (hc : 0 ≤ c) (hD : D = A - 2 * C + B) (hB : 0 ≤ B)
    (hC : c * C < ε / 2) : c * A - ε ≤ c * D := by
  have e : c * D = c * A - 2 * (c * C) + c * B := by rw [hD]; ring
  rw [e]
  linarith [mul_nonneg hc hB]

lemma bound_up (c A B C D M2 a t : ℝ) (ha : 0 < a) (ht : 0 < t) (htM : t * M2 < a)
    (hD : D = A - 2 * t * C + t ^ 2 * B) (hB : c * B ≤ M2)
    (h : c * A - t * a ≤ c * D) : c * C < a := by
  have e : c * D = c * A - 2 * t * (c * C) + t ^ 2 * (c * B) := by rw [hD]; ring
  rw [e] at h
  have h3 : t ^ 2 * (c * B) ≤ t ^ 2 * M2 := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have h4 : t * (t * M2) < t * a := mul_lt_mul_of_pos_left htM ht
  have h6 : 0 < t * a := mul_pos ht ha
  have h5 : t * (c * C) < t * a := by nlinarith
  exact lt_of_mul_lt_mul_left h5 ht.le

lemma bound_lo (c A B C D M2 a t : ℝ) (ha : 0 < a) (ht : 0 < t) (htM : t * M2 < a)
    (hD : D = A - 2 * (-t) * C + (-t) ^ 2 * B) (hB : c * B ≤ M2)
    (h : c * A - t * a ≤ c * D) : -a < c * C := by
  have e : c * D = c * A + 2 * t * (c * C) + t ^ 2 * (c * B) := by rw [hD]; ring
  rw [e] at h
  have h3 : t ^ 2 * (c * B) ≤ t ^ 2 * M2 := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have h4 : t * (t * M2) < t * a := mul_lt_mul_of_pos_left htM ht
  have h6 : 0 < t * a := mul_pos ht ha
  have h5 : t * (-a) < t * (c * C) := by nlinarith
  exact lt_of_mul_lt_mul_left h5 ht.le

theorem main : Hypothesis → Result := by
  intro H X _ _ T hT hE f hf x ε hε
  have h := H X T hT hE f hf x
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hε))] with N hN
  exact pred_alg (1 / (N : ℝ)) _ _ _ _ ε (by positivity)
    (sq_expand1 N (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ)) (fun n => f (T^[n] x)))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN

theorem reverse : Result → Hypothesis := by
  intro R X _ _ T hT hE f hf x
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hsq : ∀ y, (f y) ^ 2 ≤ M ^ 2 := by
    intro y
    have h0 := hM y (Set.mem_univ y)
    rw [Real.norm_eq_abs] at h0
    have h := abs_le.1 h0
    nlinarith [h.1, h.2]
  have hB : ∀ N : ℕ, (1 / (N : ℝ)) * ∑ n ∈ range N, (f (T^[n] x)) ^ 2 ≤ M ^ 2 := by
    intro N
    have h1 : ∑ n ∈ range N, (f (T^[n] x)) ^ 2 ≤ ∑ n ∈ range N, M ^ 2 :=
      Finset.sum_le_sum fun n _ => hsq _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      exact sq_nonneg M
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.2 hNpos))
      rw [← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul] at h2
      exact h2
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have ha' : 0 < -a := neg_pos.2 ha
    have ht : 0 < -a / (M ^ 2 + 1) := div_pos ha' (by positivity)
    have htM : -a / (M ^ 2 + 1) * M ^ 2 < -a := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hev := R X T hT hE (fun y => (-(-a / (M ^ 2 + 1))) * f y)
      (continuous_const.mul hf) x ((-a / (M ^ 2 + 1)) * (-a)) (mul_pos ht ha')
    filter_upwards [hev] with N hN
    have key := bound_lo (1 / (N : ℝ)) _ _ _ _ (M ^ 2) (-a) (-a / (M ^ 2 + 1)) ha' ht htM
      (sq_expand' N (-(-a / (M ^ 2 + 1)))
        (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ)) (fun n => f (T^[n] x)))
      (hB N) hN
    rw [neg_neg] at key
    exact key
  · have ht : 0 < a / (M ^ 2 + 1) := div_pos ha (by positivity)
    have htM : a / (M ^ 2 + 1) * M ^ 2 < a := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hev := R X T hT hE (fun y => (a / (M ^ 2 + 1)) * f y)
      (continuous_const.mul hf) x ((a / (M ^ 2 + 1)) * a) (mul_pos ht ha)
    filter_upwards [hev] with N hN
    exact bound_up (1 / (N : ℝ)) _ _ _ _ (M ^ 2) a (a / (M ^ 2 + 1)) ha ht htM
      (sq_expand' N (a / (M ^ 2 + 1))
        (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ)) (fun n => f (T^[n] x)))
      (hB N) hN
