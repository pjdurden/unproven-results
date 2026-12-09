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

/-- No zero-entropy topological dynamical system tracks the Möbius function:
for every compact metric `X`, continuous zero-entropy `T`, continuous `f` and point `x`,
eventually `∑_{n<N} |μ(n) - f(Tⁿ x)| ≥ N/5`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      ∀ᶠ N : ℕ in atTop,
        (N : ℝ) / 5 ≤
          ∑ n ∈ range N, |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)|

-- @@ Proof
open Filter Topology Finset

lemma card_mult_le (N k : ℕ) (hk : 0 < k) :
    ((Ioc 0 N).filter (fun n => k ∣ n)).card ≤ N / k := by
  have hsub : (Ioc 0 N).filter (fun n => k ∣ n) ⊆
      (Ioc 0 (N / k)).image (fun m => k * m) := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨h0, hN⟩, ⟨m, rfl⟩⟩ := hn
    rw [mem_image]
    refine ⟨m, ?_, rfl⟩
    rw [mem_Ioc]
    refine ⟨Nat.pos_of_ne_zero ?_, ?_⟩
    · rintro rfl
      simp at h0
    · rw [Nat.le_div_iff_mul_le hk, mul_comm]
      exact hN
  calc ((Ioc 0 N).filter (fun n => k ∣ n)).card
      ≤ ((Ioc 0 (N / k)).image (fun m => k * m)).card := card_le_card hsub
    _ ≤ (Ioc 0 (N / k)).card := card_image_le
    _ = N / k := by simp

lemma nonsq_card (N : ℕ) :
    ((range N).filter (fun n => ¬ Squarefree n)).card ≤
      1 + ∑ d ∈ Ico 2 (N + 1), N / (d * d) := by
  have hsub : (range N).filter (fun n => ¬ Squarefree n) ⊆
      {0} ∪ (Ico 2 (N + 1)).biUnion (fun d => (Ioc 0 N).filter (fun n => d * d ∣ n)) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    obtain ⟨hnN, hns⟩ := hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]
      exact mem_union_left _ (mem_singleton_self 0)
    · apply mem_union_right
      unfold Squarefree at hns
      push_neg at hns
      obtain ⟨y, hy, hu⟩ := hns
      rw [Nat.isUnit_iff] at hu
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_mul, zero_dvd_iff] at hy
        omega
      have hyn : y ≤ n := Nat.le_of_dvd hpos ((dvd_mul_right y y).trans hy)
      rw [mem_biUnion]
      refine ⟨y, ?_, ?_⟩
      · rw [mem_Ico]
        clear hy
        omega
      · rw [mem_filter, mem_Ioc]
        exact ⟨⟨hpos, hnN.le⟩, hy⟩
  calc ((range N).filter (fun n => ¬ Squarefree n)).card
      ≤ ({0} ∪ (Ico 2 (N + 1)).biUnion
          (fun d => (Ioc 0 N).filter (fun n => d * d ∣ n))).card := card_le_card hsub
    _ ≤ ({0} : Finset ℕ).card + ((Ico 2 (N + 1)).biUnion
          (fun d => (Ioc 0 N).filter (fun n => d * d ∣ n))).card := card_union_le _ _
    _ ≤ 1 + ∑ d ∈ Ico 2 (N + 1), ((Ioc 0 N).filter (fun n => d * d ∣ n)).card := by
        rw [card_singleton]
        exact Nat.add_le_add_left card_biUnion_le 1
    _ ≤ 1 + ∑ d ∈ Ico 2 (N + 1), N / (d * d) := by
        apply Nat.add_le_add_left
        apply sum_le_sum
        intro d hd
        rw [mem_Ico] at hd
        exact card_mult_le N (d * d) (Nat.mul_pos (by omega) (by omega))

lemma tele (M : ℕ) :
    ∑ d ∈ Ico 2 (M + 3), (1 : ℝ) / ((d : ℝ) * (d : ℝ)) ≤ 3 / 4 - 1 / ((M : ℝ) + 2) := by
  induction M with
  | zero =>
    first
    | (rw [show (0 : ℕ) + 3 = 2 + 1 from rfl, Finset.sum_Ico_succ_top (le_refl 2),
          Finset.Ico_self, Finset.sum_empty]
       norm_num)
    | (norm_num [Finset.sum_Ico_eq_sum_range]; done)
  | succ M ih =>
    rw [show M + 1 + 3 = M + 3 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ M + 3)]
    have key : (1 : ℝ) / (((M + 3 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ)) ≤
        1 / ((M : ℝ) + 2) - 1 / (((M + 1 : ℕ) : ℝ) + 2) := by
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [ih, key]

lemma sum_inv_sq (M : ℕ) : ∑ d ∈ Ico 2 M, (1 : ℝ) / ((d : ℝ) * (d : ℝ)) ≤ 3 / 4 := by
  calc ∑ d ∈ Ico 2 M, (1 : ℝ) / ((d : ℝ) * (d : ℝ))
      ≤ ∑ d ∈ Ico 2 (M + 3), (1 : ℝ) / ((d : ℝ) * (d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
          (fun i _ _ => by positivity)
    _ ≤ 3 / 4 - 1 / ((M : ℝ) + 2) := tele M
    _ ≤ 3 / 4 := by
        have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 2) := by positivity
        linarith

lemma nonsq_real (N : ℕ) :
    (((range N).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ 1 + 3 / 4 * (N : ℝ) := by
  have h1 := nonsq_card N
  have h2 : ((∑ d ∈ Ico 2 (N + 1), N / (d * d) : ℕ) : ℝ) ≤ 3 / 4 * (N : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ d ∈ Ico 2 (N + 1), ((N / (d * d) : ℕ) : ℝ)
        ≤ ∑ d ∈ Ico 2 (N + 1), (N : ℝ) * (1 / ((d : ℝ) * (d : ℝ))) := by
          apply sum_le_sum
          intro d _
          calc ((N / (d * d) : ℕ) : ℝ) ≤ (N : ℝ) / ((d * d : ℕ) : ℝ) := Nat.cast_div_le
            _ = (N : ℝ) * (1 / ((d : ℝ) * (d : ℝ))) := by push_cast; ring
      _ = (N : ℝ) * ∑ d ∈ Ico 2 (N + 1), 1 / ((d : ℝ) * (d : ℝ)) := by rw [mul_sum]
      _ ≤ (N : ℝ) * (3 / 4) := mul_le_mul_of_nonneg_left (sum_inv_sq _) (Nat.cast_nonneg _)
      _ = 3 / 4 * (N : ℝ) := by ring
  have h3 : (((range N).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
      ((1 + ∑ d ∈ Ico 2 (N + 1), N / (d * d) : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_add, Nat.cast_one] at h3
  linarith

lemma pointwise_bound (n : ℕ) (a : ℝ) :
    (1 : ℝ) - (if ¬ Squarefree n then (1 : ℝ) else 0)
      - ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a
      ≤ |((ArithmeticFunction.moebius n : ℤ) : ℝ) - a| := by
  by_cases hs : Squarefree n
  · rw [if_neg (not_not.mpr hs)]
    have hm : (ArithmeticFunction.moebius n : ℤ) = 1 ∨
        (ArithmeticFunction.moebius n : ℤ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
      exact neg_one_pow_eq_or ℤ _
    rcases hm with h | h
    · rw [h]
      simp only [Int.cast_one]
      exact le_abs.mpr (Or.inl (by linarith))
    · rw [h]
      simp only [Int.cast_neg, Int.cast_one]
      exact le_abs.mpr (Or.inr (by linarith))
  · rw [if_pos hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg]
    linarith [abs_nonneg a]

theorem main : Hypothesis → Result := by
  intro hH
  unfold Result
  intro X _ _ T hT hent f hf x
  have hlim := hH X T hT hent f hf x
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (1 / 40) (by norm_num),
    eventually_ge_atTop 40] with N hN hN40
  rw [Real.dist_eq, sub_zero] at hN
  have h40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN40
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlt := (abs_lt.mp hN).2
  have h2 := mul_lt_mul_of_pos_left hlt hNpos
  rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at h2
  have hsum : ∑ n ∈ range N, ((1 : ℝ) - (if ¬ Squarefree n then (1 : ℝ) else 0)
        - ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))
      ≤ ∑ n ∈ range N, |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| :=
    sum_le_sum (fun n _ => pointwise_bound n (f (T^[n] x)))
  have hcard : ∑ n ∈ range N, (if ¬ Squarefree n then (1 : ℝ) else 0) =
      (((range N).filter (fun n => ¬ Squarefree n)).card : ℝ) := by
    first
    | (rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one])
    | (rw [sum_boole])
    | (simp [sum_boole])
  have h1 : ∑ n ∈ range N, (1 : ℝ) = (N : ℝ) := by simp
  rw [sum_sub_distrib, sum_sub_distrib, h1, hcard] at hsum
  linarith [nonsq_real N]
