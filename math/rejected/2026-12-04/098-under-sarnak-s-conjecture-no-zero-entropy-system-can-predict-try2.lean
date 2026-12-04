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

/-- No zero-entropy topological dynamical system on a compact metric space predicts the
Möbius function with asymptotic mean-square error below `1/3`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X, ∀ ε : ℝ, ε > 0 →
      ∀ᶠ N : ℕ in atTop,
        1 / 3 - ε ≤ (1 / (N : ℝ)) *
          ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2

-- @@ Proof
open Filter Topology Finset

lemma inv_sq_sum_le (M : ℕ) :
    ∑ k ∈ range M, 1 / (((k : ℝ) + 2) * ((k : ℝ) + 2)) ≤ 2 / 3 - 2 / (2 * (M : ℝ) + 3) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h1 : (2 * (M : ℝ) + 3) ≠ 0 := by positivity
    have h2 : (2 * (M : ℝ) + 5) ≠ 0 := by positivity
    have h3 : ((M : ℝ) + 2) * ((M : ℝ) + 2) ≠ 0 := by positivity
    have key : 2 / (2 * (M : ℝ) + 3) - 2 / (2 * (M : ℝ) + 5)
        - 1 / (((M : ℝ) + 2) * ((M : ℝ) + 2))
        = 1 / ((2 * (M : ℝ) + 3) * (2 * (M : ℝ) + 5) * (((M : ℝ) + 2) * ((M : ℝ) + 2))) := by
      field_simp <;> ring
    have hpos : 0 < 1 / ((2 * (M : ℝ) + 3) * (2 * (M : ℝ) + 5)
        * (((M : ℝ) + 2) * ((M : ℝ) + 2))) := by positivity
    have e : (2 : ℝ) * ((M + 1 : ℕ) : ℝ) + 3 = 2 * (M : ℝ) + 5 := by
      push_cast <;> ring
    have e' : 2 / ((2 : ℝ) * ((M + 1 : ℕ) : ℝ) + 3) = 2 / (2 * (M : ℝ) + 5) := by
      rw [e]
    linarith [ih, key, hpos, e']

lemma sum_moebius_sq_ge (N : ℕ) :
    (N : ℝ) / 3 - 1 ≤ ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 := by
  classical
  have hcover : (range N).filter (fun n => ¬ Squarefree n) ⊆
      insert 0 ((range N).biUnion
        (fun k => (Ioc 0 N).filter (fun n => (k + 2) * (k + 2) ∣ n))) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hns⟩ := hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      have hex : ∃ x : ℕ, x * x ∣ n ∧ ¬ IsUnit x := by
        by_contra hc
        push_neg at hc
        exact hns hc
      obtain ⟨x, hx, hxu⟩ := hex
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact hxu isUnit_one
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_mul, zero_dvd_iff] at hx
        omega
      have hxn : x ≤ n := Nat.le_of_dvd hpos (dvd_trans (dvd_mul_right x x) hx)
      refine ⟨x - 2, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · simp only [Finset.mem_filter, Finset.mem_Ioc]
        have e : x - 2 + 2 = x := by omega
        rw [e]
        exact ⟨⟨hpos, by omega⟩, hx⟩
  have hnat : ((range N).filter (fun n => ¬ Squarefree n)).card ≤
      1 + ∑ k ∈ range N, N / ((k + 2) * (k + 2)) := by
    have a1 := Finset.card_le_card hcover
    have a2 : (insert 0 ((range N).biUnion
        (fun k => (Ioc 0 N).filter (fun n => (k + 2) * (k + 2) ∣ n)))).card ≤
        ((range N).biUnion
        (fun k => (Ioc 0 N).filter (fun n => (k + 2) * (k + 2) ∣ n))).card + 1 :=
      Finset.card_insert_le _ _
    have a3 : ((range N).biUnion
        (fun k => (Ioc 0 N).filter (fun n => (k + 2) * (k + 2) ∣ n))).card ≤
        ∑ k ∈ range N, ((Ioc 0 N).filter (fun n => (k + 2) * (k + 2) ∣ n)).card :=
      Finset.card_biUnion_le
    have a4 : ∑ k ∈ range N, ((Ioc 0 N).filter (fun n => (k + 2) * (k + 2) ∣ n)).card
        = ∑ k ∈ range N, N / ((k + 2) * (k + 2)) := by
      apply Finset.sum_congr rfl
      intro k _
      first
        | exact Nat.Ioc_filter_dvd_card_eq_div N ((k + 2) * (k + 2))
        | convert Nat.Ioc_filter_dvd_card_eq_div N ((k + 2) * (k + 2))
    omega
  have hterm : ∀ k ∈ range N, (((N / ((k + 2) * (k + 2)) : ℕ)) : ℝ) ≤
      (N : ℝ) * (1 / (((k : ℝ) + 2) * ((k : ℝ) + 2))) := by
    intro k _
    calc (((N / ((k + 2) * (k + 2)) : ℕ)) : ℝ)
        ≤ (N : ℝ) / (((k + 2) * (k + 2) : ℕ) : ℝ) := Nat.cast_div_le
      _ = (N : ℝ) * (1 / (((k : ℝ) + 2) * ((k : ℝ) + 2))) := by push_cast <;> ring
  have hreal : (((range N).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
      1 + 2 * (N : ℝ) / 3 := by
    have b1 : (((range N).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
        1 + ∑ k ∈ range N, (((N / ((k + 2) * (k + 2)) : ℕ)) : ℝ) := by
      exact_mod_cast hnat
    have b2 : ∑ k ∈ range N, (((N / ((k + 2) * (k + 2)) : ℕ)) : ℝ) ≤
        ∑ k ∈ range N, (N : ℝ) * (1 / (((k : ℝ) + 2) * ((k : ℝ) + 2))) :=
      Finset.sum_le_sum hterm
    have b3 : ∑ k ∈ range N, (N : ℝ) * (1 / (((k : ℝ) + 2) * ((k : ℝ) + 2))) =
        (N : ℝ) * ∑ k ∈ range N, 1 / (((k : ℝ) + 2) * ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
    have b4 := inv_sq_sum_le N
    have b6 : 0 ≤ 2 / (2 * (N : ℝ) + 3) := by positivity
    have b7 : ∑ k ∈ range N, 1 / (((k : ℝ) + 2) * ((k : ℝ) + 2)) ≤ 2 / 3 := by linarith
    have b8 : (N : ℝ) * ∑ k ∈ range N, 1 / (((k : ℝ) + 2) * ((k : ℝ) + 2)) ≤ (N : ℝ) * (2 / 3) :=
      mul_le_mul_of_nonneg_left b7 (Nat.cast_nonneg N)
    linarith
  have hsum : ∀ n ∈ range N, (1 : ℝ) - (if ¬ Squarefree n then (1 : ℝ) else 0) ≤
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 := by
    intro n _
    by_cases h : Squarefree n
    · rw [if_neg (not_not.mpr h)]
      have h1 : |ArithmeticFunction.moebius n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      have h2 : ArithmeticFunction.moebius n ≠ 0 :=
        ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr h
      obtain ⟨a, b⟩ := abs_le.mp h1
      have h3 : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
        omega
      rcases h3 with h3 | h3 <;> norm_num [h3]
    · rw [if_pos h]
      nlinarith [sq_nonneg (((ArithmeticFunction.moebius n : ℤ) : ℝ))]
  have hA : ∑ n ∈ range N, ((1 : ℝ) - (if ¬ Squarefree n then (1 : ℝ) else 0)) =
      (N : ℝ) - ∑ n ∈ range N, (if ¬ Squarefree n then (1 : ℝ) else 0) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hB : ∑ n ∈ range N, (if ¬ Squarefree n then (1 : ℝ) else 0) =
      (((range N).filter (fun n => ¬ Squarefree n)).card : ℝ) := by
    first
      | (rw [Finset.natCast_card_filter]; done)
      | (rw [Finset.card_filter]; push_cast; done)
      | (simp [Finset.sum_boole]; done)
      | (simp; done)
  have hC := Finset.sum_le_sum hsum
  linarith [hA, hB, hC, hreal]

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  unfold Result
  intro X _ _ T hT hE f hf x ε hε
  have h := hH X T hT hE f hf x
  have hev1 := h.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 4 by linarith))
  have hev2 := (tendsto_one_div_atTop_nhds_zero_nat).eventually
    (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by linarith))
  filter_upwards [hev1, hev2, eventually_gt_atTop 0] with N h1 h2 h3
  have hN : (0 : ℝ) < N := by exact_mod_cast h3
  have key : (1 / (N : ℝ)) * (N : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hN)
  have hu : (0 : ℝ) ≤ 1 / (N : ℝ) := le_of_lt (one_div_pos.mpr hN)
  have hP := sum_moebius_sq_ge N
  have hexp : ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2
      - 2 * ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)
      ≤ ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro n _
    nlinarith [sq_nonneg (f (T^[n] x))]
  have h1' : (1 / (N : ℝ)) *
      ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x) < ε / 4 := h1
  have h2' : 1 / (N : ℝ) < ε / 2 := h2
  have hprod := mul_le_mul_of_nonneg_left hexp hu
  have hprod2 := mul_le_mul_of_nonneg_left hP hu
  nlinarith [hprod, hprod2, key, h1', h2', hu]
