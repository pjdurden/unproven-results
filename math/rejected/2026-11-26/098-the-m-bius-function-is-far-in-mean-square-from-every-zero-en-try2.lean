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

/-- The Möbius function stays at mean-square distance at least `1/√5` from every
sequence `n ↦ f(Tⁿ x)` produced by a zero-entropy topological dynamical system. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      ∀ᶠ N : ℕ in atTop, (1 / 5 : ℝ) ≤ (1 / (N : ℝ)) *
        ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2

-- @@ Proof
open Filter Topology Finset

lemma mu_sq_eq (n : ℕ) :
    ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 = 1 - (if ¬ Squarefree n then (1:ℝ) else 0) := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    have hk : ∀ k : ℕ, (((-1 : ℤ) ^ k : ℤ) : ℝ) ^ 2 = 1 := by
      intro k
      push_cast
      rw [← pow_mul, pow_mul']
      norm_num
    rw [hk]
    simp [h]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp [h]

lemma card_mult_le (N m : ℕ) (hm : 0 < m) :
    (((range N).filter (fun n => n ≠ 0 ∧ m ∣ n)).card : ℝ) ≤ (N : ℝ) / m := by
  have hsub : (range N).filter (fun n => n ≠ 0 ∧ m ∣ n) ⊆
      (Icc 1 (N / m)).image (fun k => k * m) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨hnN, hn0, k, rfl⟩ := hn
    rw [mem_image]
    refine ⟨k, ?_, by ring⟩
    rw [mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hn0
      · exact h
    · rw [Nat.le_div_iff_mul_le hm, mul_comm]
      exact hnN.le
  have h1 := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
  calc (((range N).filter (fun n => n ≠ 0 ∧ m ∣ n)).card : ℝ) ≤ ((N / m : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := h2

lemma nonsq_subset (N : ℕ) :
    (range N).filter (fun n => ¬ Squarefree n) ⊆
      {0} ∪ (Ico 2 N).biUnion (fun d => (range N).filter (fun n => n ≠ 0 ∧ d * d ∣ n)) := by
  intro n hn
  simp only [mem_filter, mem_range] at hn
  obtain ⟨hnN, hsq⟩ := hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · simp [h0]
  · apply mem_union_right
    rw [mem_biUnion]
    unfold Squarefree at hsq
    push_neg at hsq
    obtain ⟨x, hx, hu⟩ := hsq
    have hx1 : x ≠ 1 := fun h => hu (by rw [h]; exact isUnit_one)
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
      omega
    have hxle : x * x ≤ n := Nat.le_of_dvd hpos hx
    have hxx : x ≤ x * x := Nat.le_mul_self x
    have hxN : x < N := lt_of_le_of_lt (hxx.trans hxle) hnN
    refine ⟨x, ?_, ?_⟩
    · rw [mem_Ico]
      constructor
      · omega
      · exact hxN
    · simp only [mem_filter, mem_range]
      exact ⟨hnN, by omega, hx⟩

lemma sum_inv_sq_le (M : ℕ) :
    ∑ d ∈ Ico 2 (M + 3), (1 : ℝ) / ((d : ℝ) * d) ≤ 3 / 4 - 1 / ((M : ℝ) + 2) := by
  induction M with
  | zero => norm_num [Finset.sum_Ico_eq_sum_range]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 3)]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (((k + 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 3 := by push_cast; ring
    have e2 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
    rw [e1, e2]
    have h1 : (1:ℝ) / (((k:ℝ) + 3) * ((k:ℝ) + 3)) ≤ 1 / ((k:ℝ) + 2) - 1 / ((k:ℝ) + 3) := by
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      have e3 : (1 * ((k:ℝ) + 3) - ((k:ℝ) + 2) * 1) = 1 := by ring
      rw [e3]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

lemma sum_inv_sq_le' (M : ℕ) :
    ∑ d ∈ Ico 2 M, (1 : ℝ) / ((d : ℝ) * d) ≤ 3 / 4 := by
  have hsub : Ico 2 M ⊆ Ico 2 (M + 3) := Ico_subset_Ico le_rfl (by omega)
  have h1 := sum_le_sum_of_subset_of_nonneg hsub
    (fun d _ _ => by positivity : ∀ d ∈ Ico 2 (M + 3), d ∉ Ico 2 M → (0:ℝ) ≤ 1 / ((d : ℝ) * d))
  have h2 := sum_inv_sq_le M
  have h3 : (0:ℝ) < 1 / ((M : ℝ) + 2) := by positivity
  linarith

lemma card_nonsq_le (N : ℕ) :
    (((range N).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ 1 + (N : ℝ) * (3 / 4) := by
  have h1 := card_le_card (nonsq_subset N)
  have h2 := card_union_le ({0} : Finset ℕ)
    ((Ico 2 N).biUnion (fun d => (range N).filter (fun n => n ≠ 0 ∧ d * d ∣ n)))
  have h3 := card_biUnion_le (s := Ico 2 N)
    (t := fun d => (range N).filter (fun n => n ≠ 0 ∧ d * d ∣ n))
  simp only [card_singleton] at h2
  have h7n : ((range N).filter (fun n => ¬ Squarefree n)).card ≤
      1 + ∑ d ∈ Ico 2 N, ((range N).filter (fun n => n ≠ 0 ∧ d * d ∣ n)).card := by
    omega
  have h7 : (((range N).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
      1 + ∑ d ∈ Ico 2 N, (((range N).filter (fun n => n ≠ 0 ∧ d * d ∣ n)).card : ℝ) := by
    exact_mod_cast h7n
  have h4 : (∑ d ∈ Ico 2 N, (((range N).filter (fun n => n ≠ 0 ∧ d * d ∣ n)).card : ℝ)) ≤
      ∑ d ∈ Ico 2 N, (N : ℝ) * (1 / ((d : ℝ) * d)) := by
    apply sum_le_sum
    intro d hd
    rw [mem_Ico] at hd
    have := card_mult_le N (d * d) (Nat.mul_pos (by omega) (by omega))
    rw [mul_one_div]
    push_cast at this
    exact this
  rw [← mul_sum] at h4
  have h5 := sum_inv_sq_le' N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h6 : (N : ℝ) * ∑ d ∈ Ico 2 N, (1 / ((d : ℝ) * d)) ≤ N * (3 / 4) :=
    mul_le_mul_of_nonneg_left h5 hN
  linarith

lemma sum_mu_sq_ge (N : ℕ) :
    (N : ℝ) / 4 - 1 ≤ ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 := by
  rw [sum_congr rfl (fun n _ => mu_sq_eq n), sum_sub_distrib]
  simp only [sum_boole, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hc := card_nonsq_le N
  linarith

theorem main : Hypothesis → Result := by
  intro hH X _ _ T hT hE f hf x
  have hlim := hH X T hT hE f hf x
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hlim (1 / 80) (by norm_num)
  rw [Filter.eventually_atTop]
  refine ⟨max N0 40, fun N hN => ?_⟩
  have h1 := hN0 N (le_of_max_le_left hN)
  have h40 : (40:ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  rw [Real.dist_eq, sub_zero] at h1
  have hc := (abs_lt.mp h1).2
  have hpos : (0:ℝ) < N := by linarith
  have hN0' : (N:ℝ) ≠ 0 := hpos.ne'
  have hS := mul_lt_mul_of_pos_left hc hpos
  rw [← mul_assoc, mul_one_div_cancel hN0', one_mul] at hS
  have hsq := sum_mu_sq_ge N
  have hineq : ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2
      - 2 * (((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)))
      ≤ ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2 := by
    apply sum_le_sum
    intro n _
    nlinarith [sq_nonneg (f (T^[n] x))]
  rw [sum_sub_distrib, ← mul_sum] at hineq
  have hQ : (N:ℝ) / 5 ≤
      ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2 := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left hQ (le_of_lt (one_div_pos.mpr hpos))
  rw [← mul_div_assoc, one_div_mul_cancel hN0'] at h2
  exact h2
