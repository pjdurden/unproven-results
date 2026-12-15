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

/-- No zero-entropy topological dynamical system computes the Möbius function on the
large squarefree integers: for every compact metric system `(X, T)` of zero topological
entropy, every continuous observable `f`, every point `x` and every cutoff `M`, there is
some squarefree `n ≥ M` at which `f (Tⁿ x)` differs from `μ n`. The values of the
observable at integers that are not squarefree are irrelevant. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ (x : X) (M : ℕ),
      ∃ n : ℕ, M ≤ n ∧ Squarefree n ∧
        f (T^[n] x) ≠ ((ArithmeticFunction.moebius n : ℤ) : ℝ)

-- @@ Proof
open Filter Topology Finset

lemma not_squarefree_of_moebius_eq_zero {n : ℕ}
    (h : (ArithmeticFunction.moebius n : ℤ) = 0) : ¬ Squarefree n := by
  intro hsq
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq] at h
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with he | ho
  · rw [he.neg_one_pow] at h
    exact one_ne_zero h
  · rw [ho.neg_one_pow] at h
    norm_num at h

lemma moebius_sq_eq (n : ℕ) :
    ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2
      = if (ArithmeticFunction.moebius n : ℤ) = 0 then (0 : ℝ) else 1 := by
  by_cases h : (ArithmeticFunction.moebius n : ℤ) = 0
  · simp [h]
  · have hsq : Squarefree n := by
      by_contra hns
      exact h (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns)
    rw [if_neg h, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with he | ho
    · rw [he.neg_one_pow]; norm_num
    · rw [ho.neg_one_pow]; norm_num

lemma inv_sq_tail (k : ℕ) :
    ∑ d ∈ Ico 3 (k + 3), (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 2 - 1 / ((k : ℝ) + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hstep : ∑ d ∈ Ico 3 (k + 1 + 3), (1 : ℝ) / (d : ℝ) ^ 2
          = (∑ d ∈ Ico 3 (k + 3), (1 : ℝ) / (d : ℝ) ^ 2) + 1 / ((k : ℝ) + 3) ^ 2 := by
        rw [show k + 1 + 3 = (k + 3) + 1 from rfl,
          Finset.sum_Ico_succ_top (by omega : 3 ≤ k + 3)]
        push_cast
        ring_nf
      have hgoal : (1 : ℝ) / 2 - 1 / ((((k + 1 : ℕ)) : ℝ) + 2)
          = 1 / 2 - 1 / ((k : ℝ) + 3) := by
        push_cast
        ring_nf
      rw [hstep, hgoal]
      have h1 : (1 : ℝ) / ((k : ℝ) + 3) ^ 2 ≤ 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        apply one_div_le_one_div_of_le
        · nlinarith
        · nlinarith
      have h2 : (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3))
          = 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) := by
        have h2a : ((k : ℝ) + 2) ≠ 0 := by nlinarith
        have h2b : ((k : ℝ) + 3) ≠ 0 := by nlinarith
        field_simp
        ring
      linarith [ih]

lemma inv_sq_sum_le (N : ℕ) : ∑ d ∈ Ico 2 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 := by
  rcases Nat.lt_or_ge N 3 with hN | hN
  · rw [Finset.Ico_eq_empty (by omega : ¬ 2 < N)]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    have hfirst : ∑ d ∈ Ico 2 (k + 3), (1 : ℝ) / (d : ℝ) ^ 2
        = 1 / 4 + ∑ d ∈ Ico 3 (k + 3), (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k + 3)]
      norm_num
    rw [hfirst]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h3 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by
      apply div_pos one_pos
      linarith
    linarith [inv_sq_tail k]

lemma card_multiples_le (N d : ℕ) (hd : 0 < d) :
    ((range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n)).card ≤ (N - 1) / d ^ 2 := by
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hmain : ((range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n)).card
      ≤ (Icc 1 ((N - 1) / d ^ 2)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / d ^ 2) ?_ ?_
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnN, hn0, hdvd⟩ := hn
      have hle : d ^ 2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      have hlow : 1 ≤ n / d ^ 2 := Nat.div_pos hle hd2
      have hn1 : n ≤ N - 1 := by omega
      have hupp : n / d ^ 2 ≤ (N - 1) / d ^ 2 := Nat.div_le_div_right hn1
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlow, hupp⟩)
    · intro a ha b hb hab
      have hda : d ^ 2 ∣ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.2
      have hdb : d ^ 2 ∣ b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.2
      have hab' : a / d ^ 2 = b / d ^ 2 := hab
      calc a = a / d ^ 2 * d ^ 2 := (Nat.div_mul_cancel hda).symm
        _ = b / d ^ 2 * d ^ 2 := by rw [hab']
        _ = b := Nat.div_mul_cancel hdb
  simpa using hmain

lemma card_moebius_zero_le (N : ℕ) :
    ((((range N).filter (fun n => (ArithmeticFunction.moebius n : ℤ) = 0)).card : ℝ))
      ≤ 1 + 3 / 4 * (N : ℝ) := by
  have hsub : (range N).filter (fun n => (ArithmeticFunction.moebius n : ℤ) = 0) ⊆
      insert 0 ((Ico 2 N).biUnion
        (fun d => (range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n))) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hn0⟩ := hn
    rcases eq_or_ne n 0 with rfl | hne
    · exact Finset.mem_insert_self 0 _
    · have hnsq : ¬ Squarefree n := not_squarefree_of_moebius_eq_zero hn0
      obtain ⟨d, hdvd, hdu⟩ : ∃ d, d * d ∣ n ∧ ¬ IsUnit d := by
        by_contra hc
        apply hnsq
        intro d hd
        by_contra hu
        exact hc ⟨d, hd, hu⟩
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [Nat.zero_mul, zero_dvd_iff] at hdvd
        exact hne hdvd
      have hd1 : d ≠ 1 := by
        rintro rfl
        exact hdu isUnit_one
      have hdn : d * d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
      have hdd : d ≤ d * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hd0)
      have hdN : d < N := lt_of_le_of_lt (le_trans hdd hdn) hnN
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨d, Finset.mem_Ico.mpr ⟨by omega, hdN⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hne, by rwa [pow_two]⟩
  have hcard : ((range N).filter (fun n => (ArithmeticFunction.moebius n : ℤ) = 0)).card
      ≤ 1 + ∑ d ∈ Ico 2 N, ((range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n)).card := by
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans (Finset.card_insert_le _ _) ?_
    have hb := Finset.card_biUnion_le (s := Ico 2 N)
      (t := fun d => (range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n))
    omega
  have hreal : ((((range N).filter (fun n => (ArithmeticFunction.moebius n : ℤ) = 0)).card : ℝ))
      ≤ 1 + ∑ d ∈ Ico 2 N,
          (((range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n)).card : ℝ) := by
    exact_mod_cast hcard
  have hterm : ∀ d ∈ Ico 2 N,
      (((range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n)).card : ℝ)
        ≤ (N : ℝ) * (1 / (d : ℝ) ^ 2) := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Ico.mp hd).1
    have hdpos : 0 < d := by omega
    have h1 := card_multiples_le N d hdpos
    have h3 : (((N - 1 : ℕ)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    calc (((range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n)).card : ℝ)
        ≤ ((((N - 1) / d ^ 2 : ℕ)) : ℝ) := by exact_mod_cast h1
      _ ≤ (((N - 1 : ℕ)) : ℝ) / (((d ^ 2 : ℕ)) : ℝ) := Nat.cast_div_le
      _ = (((N - 1 : ℕ)) : ℝ) * (((d : ℝ) ^ 2)⁻¹) := by
          rw [div_eq_mul_inv]; push_cast; ring
      _ ≤ (N : ℝ) * (((d : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (N : ℝ) * (1 / (d : ℝ) ^ 2) := by rw [one_div]
  have hsum : ∑ d ∈ Ico 2 N, (((range N).filter (fun n => n ≠ 0 ∧ d ^ 2 ∣ n)).card : ℝ)
      ≤ ∑ d ∈ Ico 2 N, (N : ℝ) * (1 / (d : ℝ) ^ 2) := Finset.sum_le_sum hterm
  have hfac : ∑ d ∈ Ico 2 N, (N : ℝ) * (1 / (d : ℝ) ^ 2)
      = (N : ℝ) * ∑ d ∈ Ico 2 N, (1 / (d : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
  have hN0' : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hkey : (N : ℝ) * ∑ d ∈ Ico 2 N, (1 / (d : ℝ) ^ 2) ≤ (N : ℝ) * (3 / 4) :=
    mul_le_mul_of_nonneg_left (inv_sq_sum_le N) hN0'
  linarith [hreal, hsum, hfac, hkey]

lemma sum_sq_moebius_lower (N : ℕ) :
    (N : ℝ) / 4 - 1 ≤ ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 := by
  have key : ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2
      = (N : ℝ)
        - ((((range N).filter (fun n => (ArithmeticFunction.moebius n : ℤ) = 0)).card : ℝ)) := by
    have h1 : ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2
        = ∑ n ∈ range N,
            ((1 : ℝ) - (if (ArithmeticFunction.moebius n : ℤ) = 0 then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [moebius_sq_eq n]
      by_cases h : (ArithmeticFunction.moebius n : ℤ) = 0 <;> simp [h]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_boole]
    simp
  rw [key]
  have hc := card_moebius_zero_le N
  linarith

theorem main : Hypothesis → Result := by
  intro H X instM instC T hT hent f hf x M
  by_contra hcon
  have hcon' : ∀ n : ℕ, M ≤ n → Squarefree n →
      f (T^[n] x) = ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
    intro n hn hs
    by_contra hne
    exact hcon ⟨n, hn, hs, hne⟩
  have hmu := H X T hT hent f hf x
  have hpos : (0 : ℝ) < 1 / 8 := by norm_num
  have hev : ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ)) * ∑ n ∈ range N,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x) < 1 / 8 :=
    hmu (Iio_mem_nhds hpos)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  set C : ℝ := (∑ n ∈ range M, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))
      - ∑ n ∈ range M, ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 with hC
  obtain ⟨N, hNN0, hNM, hNbig⟩ :
      ∃ N : ℕ, N0 ≤ N ∧ M ≤ N ∧ 8 * (|C| + 1) ≤ (N : ℝ) := by
    refine ⟨max (max N0 M) (⌈8 * (|C| + 1)⌉₊),
      le_trans (le_max_left N0 M) (le_max_left _ _),
      le_trans (le_max_right N0 M) (le_max_left _ _), ?_⟩
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast Nat.cast_le.mpr (le_max_right (max N0 M) (⌈8 * (|C| + 1)⌉₊))
  have hCabs : (0 : ℝ) ≤ |C| := abs_nonneg C
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hsplit : ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)
      = C + ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 := by
    rw [hC,
      ← Finset.sum_range_add_sum_Ico
        (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)) hNM,
      ← Finset.sum_range_add_sum_Ico
        (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2) hNM]
    have h2 : ∑ n ∈ Ico M N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x)
        = ∑ n ∈ Ico M N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      by_cases hs : Squarefree n
      · rw [hcon' n (Finset.mem_Ico.mp hn).1 hs]
        ring
      · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    rw [h2]
    ring
  have hlow := sum_sq_moebius_lower N
  have habs : -C ≤ |C| := neg_le_abs C
  have h1 : (N : ℝ) / 8 ≤ C + ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 := by
    linarith
  have hinv : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have hfinal : (1 : ℝ) / 8
      ≤ (1 / (N : ℝ)) * ∑ n ∈ range N,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x) := by
    rw [hsplit]
    calc (1 : ℝ) / 8 = (1 / (N : ℝ)) * ((N : ℝ) / 8) := by field_simp
      _ ≤ (1 / (N : ℝ)) * (C + ∑ n ∈ range N,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hinv
  exact absurd (hN0 N hNN0) (not_lt.mpr hfinal)
