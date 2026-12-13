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

/-- Every zero-entropy orbit sequence stays at mean distance at least `1/6` from the
Möbius function, for all large `N`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      ∀ᶠ N : ℕ in atTop,
        (1 / 6 : ℝ) ≤ (1 / (N : ℝ)) *
          ∑ n ∈ range N, |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)|

-- @@ Proof
open Filter Topology Finset

lemma sum_inv_sq_le (M : ℕ) :
    ∑ d ∈ range (M + 1), (1 : ℝ) / ((d : ℝ) + 2) ^ 2 ≤ 3 / 4 - 1 / ((M : ℝ) + 2) := by
  induction M with
  | zero => norm_num [sum_range_one]
  | succ k ih =>
    rw [sum_range_succ]
    have e1 : (((k + 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 3 := by push_cast; ring
    rw [e1]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have key : 1 / ((k : ℝ) + 3) ^ 2 ≤ 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) := by
      have e : 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)
          = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        field_simp <;> ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

lemma sum_inv_sq_le' (M : ℕ) :
    ∑ d ∈ range M, (1 : ℝ) / ((d : ℝ) + 2) ^ 2 ≤ 3 / 4 := by
  cases M with
  | zero => norm_num
  | succ m =>
    have h1 := sum_inv_sq_le m
    have h2 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
    linarith

lemma card_mult_le (M q : ℕ) (hq : 0 < q) :
    (((Ioc 0 M).filter (fun n => q ∣ n)).card : ℝ) ≤ (M : ℝ) / q := by
  have hsub : (Ioc 0 M).filter (fun n => q ∣ n) ⊆
      (Ioc 0 (M / q)).image (fun k => k * q) := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨hn0, hnM⟩, k, rfl⟩ := hn
    rw [mem_image]
    refine ⟨k, ?_, Nat.mul_comm k q⟩
    rw [mem_Ioc]
    constructor
    · rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hn0
      · exact h
    · have h : k * q ≤ M := by rw [mul_comm]; exact hnM
      first
      | exact (Nat.le_div_iff_mul_le hq).2 h
      | exact (Nat.le_div_iff_mul_le' hq).2 h
  have hc : ((Ioc 0 M).filter (fun n => q ∣ n)).card ≤ M / q := by
    calc ((Ioc 0 M).filter (fun n => q ∣ n)).card
        ≤ ((Ioc 0 (M / q)).image (fun k => k * q)).card := card_le_card hsub
      _ ≤ (Ioc 0 (M / q)).card := card_image_le
      _ = M / q := by simp
  calc (((Ioc 0 M).filter (fun n => q ∣ n)).card : ℝ) ≤ ((M / q : ℕ) : ℝ) := by
        exact_mod_cast hc
    _ ≤ (M : ℝ) / q := Nat.cast_div_le

lemma card_not_sqfree_le (M : ℕ) :
    (((Ioc 0 M).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ 3 / 4 * M := by
  have hsub : (Ioc 0 M).filter (fun n => ¬ Squarefree n) ⊆
      (range M).biUnion (fun d => (Ioc 0 M).filter (fun n => (d + 2) * (d + 2) ∣ n)) := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨hn0, hnM⟩, hsq⟩ := hn
    unfold Squarefree at hsq
    push_neg at hsq
    obtain ⟨x, hx, hxu⟩ := hsq
    rw [Nat.isUnit_iff] at hxu
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_dvd_iff] at hx
      omega
    have hxx : x * x ≤ n := Nat.le_of_dvd hn0 hx
    have hxn : x ≤ n := le_trans (Nat.le_mul_self x) hxx
    rw [mem_biUnion]
    refine ⟨x - 2, mem_range.2 (by omega), ?_⟩
    rw [mem_filter, mem_Ioc]
    refine ⟨⟨hn0, hnM⟩, ?_⟩
    have e : x - 2 + 2 = x := by omega
    rw [e]
    exact hx
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := range M)
    (t := fun d => (Ioc 0 M).filter (fun n => (d + 2) * (d + 2) ∣ n))
  have h3 : ∀ d ∈ range M,
      ((((Ioc 0 M).filter (fun n => (d + 2) * (d + 2) ∣ n)).card : ℕ) : ℝ)
        ≤ (M : ℝ) * (1 / ((d : ℝ) + 2) ^ 2) := by
    intro d _
    calc ((((Ioc 0 M).filter (fun n => (d + 2) * (d + 2) ∣ n)).card : ℕ) : ℝ)
        ≤ (M : ℝ) / (((d + 2) * (d + 2) : ℕ) : ℝ) :=
          card_mult_le M ((d + 2) * (d + 2)) (by positivity)
      _ = (M : ℝ) * (1 / ((d : ℝ) + 2) ^ 2) := by push_cast; ring
  calc (((Ioc 0 M).filter (fun n => ¬ Squarefree n)).card : ℝ)
      ≤ ((∑ d ∈ range M,
          ((Ioc 0 M).filter (fun n => (d + 2) * (d + 2) ∣ n)).card : ℕ) : ℝ) := by
        exact_mod_cast le_trans h1 h2
    _ = ∑ d ∈ range M,
          ((((Ioc 0 M).filter (fun n => (d + 2) * (d + 2) ∣ n)).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
    _ ≤ ∑ d ∈ range M, (M : ℝ) * (1 / ((d : ℝ) + 2) ^ 2) := sum_le_sum h3
    _ = (M : ℝ) * ∑ d ∈ range M, (1 / ((d : ℝ) + 2) ^ 2) := by rw [mul_sum]
    _ ≤ (M : ℝ) * (3 / 4) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le' M) (Nat.cast_nonneg _)
    _ = 3 / 4 * M := by ring

lemma sum_moebius_sq_ge (M : ℕ) :
    (M : ℝ) / 4 ≤
      ∑ n ∈ range (M + 1), (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 := by
  have hsplit : ((Ioc 0 M).filter (fun n => Squarefree n)).card
      + ((Ioc 0 M).filter (fun n => ¬ Squarefree n)).card = (Ioc 0 M).card := by
    first
    | exact filter_card_add_filter_neg_card_eq_card _
    | exact card_filter_add_card_filter_not _
  have hcard : (Ioc 0 M).card = M := by simp
  have hns := card_not_sqfree_le M
  have hsq : ((((Ioc 0 M).filter (fun n => Squarefree n)).card : ℕ) : ℝ)
      ≤ ∑ n ∈ Ioc 0 M, (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_le_sum
    intro n _
    split_ifs with h
    · obtain ⟨k, hk⟩ : ∃ k, ArithmeticFunction.moebius n = (-1) ^ k :=
        ⟨_, ArithmeticFunction.moebius_apply_of_squarefree h⟩
      rw [hk]
      push_cast
      rw [← pow_mul, pow_mul']
      norm_num
    · positivity
  have hsub : ∑ n ∈ Ioc 0 M, (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2
      ≤ ∑ n ∈ range (M + 1), (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [mem_Ioc] at hn
      rw [mem_range]
      omega
    · intros
      positivity
  have htot : ((((Ioc 0 M).filter (fun n => Squarefree n)).card : ℕ) : ℝ)
      + ((((Ioc 0 M).filter (fun n => ¬ Squarefree n)).card : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast (hsplit.trans hcard)
  linarith

theorem main : Hypothesis → Result := by
  intro hH X _ _ T hT hent f hf x
  have hlim := hH X T hT hent f hf x
  have hev : ∀ᶠ N : ℕ in atTop, (1 / (N : ℝ)) *
      ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x) < 1 / 30 :=
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 30 by norm_num))
  filter_upwards [hev, eventually_ge_atTop 5] with N hN h5
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hA := sum_moebius_sq_ge M
  have hpt : ∀ n ∈ range (M + 1),
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2
        - ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)
      ≤ |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| := by
    intro n _
    have hb : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      first
      | (rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
      | exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      | (by_cases h : Squarefree n
         · obtain ⟨k, hk⟩ : ∃ k, ArithmeticFunction.moebius n = (-1) ^ k :=
             ⟨_, ArithmeticFunction.moebius_apply_of_squarefree h⟩
           rw [hk]
           push_cast
           rw [abs_pow, abs_neg, abs_one, one_pow]
         · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
           simp)
    calc ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2
          - ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)
        = ((ArithmeticFunction.moebius n : ℤ) : ℝ)
            * (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) := by ring
      _ ≤ |((ArithmeticFunction.moebius n : ℤ) : ℝ)
            * (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x))| := le_abs_self _
      _ = |((ArithmeticFunction.moebius n : ℤ) : ℝ)|
            * |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| := abs_mul _ _
      _ ≤ 1 * |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| :=
          mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| := one_mul _
  have hsum : ∑ n ∈ range (M + 1),
      (((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2
        - ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))
      ≤ ∑ n ∈ range (M + 1), |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| :=
    sum_le_sum hpt
  rw [sum_sub_distrib] at hsum
  set Nr : ℝ := ((M + 1 : ℕ) : ℝ) with hNr
  have hc : Nr = (M : ℝ) + 1 := by rw [hNr]; push_cast; ring
  have hNpos : (0 : ℝ) < Nr := by rw [hc]; positivity
  have hM : (4 : ℝ) ≤ M := by exact_mod_cast (show 4 ≤ M by omega)
  have h1 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / Nr by positivity)
  rw [mul_sub] at h1
  have h2 : (1 / 5 : ℝ) ≤ (1 / Nr) *
      ∑ n ∈ range (M + 1), (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul]
    first
    | rw [le_div_iff₀ hNpos]
    | rw [le_div_iff hNpos]
    rw [hc]
    linarith
  linarith
