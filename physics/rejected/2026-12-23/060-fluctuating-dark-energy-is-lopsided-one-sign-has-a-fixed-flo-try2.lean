-- @@ Hyp
open MeasureTheory

/-- Poisson probability mass `e^{-r} r^n / n!`. -/
def poisL (r : ℝ) (n : ℕ) : ℝ := Real.exp (-r) * r ^ n / (n.factorial : ℝ)

/-- Volume increments of nested causal pasts: `dV V 0 = V 0`, `dV V (i+1) = V (i+1) - V i`. -/
def dV (V : ℕ → ℝ) : ℕ → ℝ
  | 0 => V 0
  | i + 1 => V (i + 1) - V i

/-- Number of causal-set elements in the causal past at epoch `k`, given the numbers
`ω i` of elements sprinkled into the successive shells of the nested causal pasts. -/
def cnt (k : ℕ) (ω : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), ω i

/-- A discretely sampled FRW-type cosmic history in Planck units, carrying one Poisson
causal-set sprinkling shared by all epochs. At epoch `k`:
* `t k`     : cosmic time, positive, increasing, unbounded;
* `rhoM k`  : ambient (matter + radiation) energy density, positive;
* `V k`     : 4-volume of the observer's causal past, positive and growing (the pasts nest);
* `scaling` : standard FRW scaling, `rhoM ~ t^(-2)` and `V ~ t^4`, within constant factors;
* `P`       : one probability law on whole histories `ω : ℕ → ℕ`, where `ω i` is the
  number of elements sprinkled into the `i`-th shell. Then `cnt k ω` is the number of
  "spacetime atoms" in the causal past at epoch `k`;
* `law`     : all finite-dimensional laws are those of a unit-density Poisson sprinkling.
  The shell counts are independent and Poisson with mean the shell volume, so `cnt k` is
  Poisson with mean `V k`, and nested pasts share their atoms. This determines `P`;
* `rhoL k`  : the dark-energy density at epoch `k`, a random variable on histories with
  no restriction on its form or sign. -/
structure World : Type where
  t : ℕ → ℝ
  ht : ∀ k, 0 < t k
  htgrow : ∀ k, t k < t (k + 1)
  htunb : ∀ T : ℝ, ∃ k, T ≤ t k
  rhoM : ℕ → ℝ
  hrhoM : ∀ k, 0 < rhoM k
  V : ℕ → ℝ
  hV : ∀ k, 0 < V k
  hVgrow : ∀ k, V k < V (k + 1)
  scaling : ∃ a A : ℝ, 0 < a ∧ ∀ k,
    a ≤ rhoM k * t k ^ 2 ∧ rhoM k * t k ^ 2 ≤ A ∧ a ≤ V k / t k ^ 4 ∧ V k / t k ^ 4 ≤ A
  P : Measure (ℕ → ℕ)
  law : ∀ (k : ℕ) (s : ℕ → ℕ),
    P {ω | ∀ i ∈ Finset.range (k + 1), ω i = s i}
      = ENNReal.ofReal (∏ i ∈ Finset.range (k + 1), poisL (dV V i) (s i))
  rhoL : ℕ → (ℕ → ℕ) → ℝ

/-- Sorkin / Ahmed–Dodelson–Greene–Sorkin.
(1) Almost surely, at every epoch, the dark energy equals one fixed coupling `α` times the
    Poisson fluctuation `(N - V)/V` of the number of spacetime atoms in the causal past.
(2) It is always comparable to the ambient density: at every epoch its r.m.s. size
    `|α|/√V` lies within a factor 10 of `rhoM`. The factor is fixed, so a tiny coupling fails.
(3) It changes sign over cosmic time within single histories: for every pair of
    consecutive epochs, a positive-probability set of histories goes from `+` to `-`, and
    another goes from `-` to `+`. -/
def Hypothesis (w : World) : Prop :=
  ∃ α : ℝ, α ≠ 0 ∧
    (∀ k, ∀ᵐ ω ∂w.P, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k)) ∧
    (∀ k, w.rhoM k ^ 2 / 100 ≤ α ^ 2 / w.V k ∧ α ^ 2 / w.V k ≤ 100 * w.rhoM k ^ 2) ∧
    (∀ k, 0 < w.P {ω | 0 < w.rhoL k ω ∧ w.rhoL (k + 1) ω < 0} ∧
          0 < w.P {ω | w.rhoL k ω < 0 ∧ 0 < w.rhoL (k + 1) ω})

lemma poisL_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < poisL r n := by
  unfold poisL
  apply div_pos (mul_pos (Real.exp_pos _) (pow_pos hr n))
  exact_mod_cast Nat.factorial_pos n

lemma poisL_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ poisL r n := by
  unfold poisL
  apply div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr n))
  exact Nat.cast_nonneg _

lemma poisL_hasSum (r : ℝ) (hr : 0 ≤ r) : HasSum (fun n => poisL r n) 1 := by
  first
    | (have h : HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
          first
            | (rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ℝ r)
            | (rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r)
            | exact Real.hasSum_pow_div_factorial r
       have h2 := h.mul_left (Real.exp (-r))
       have he : Real.exp (-r) * Real.exp r = 1 := by
         rw [← Real.exp_add]
         simp
       rw [he] at h2
       convert h2 using 1
       first
         | (funext n; unfold poisL; ring)
         | (ext n; simp only [poisL]; ring))
    | (have h := ProbabilityTheory.poissonPMFRealSum ⟨r, hr⟩
       simpa [ProbabilityTheory.poissonPMFReal, poisL] using h)

/-- The Poisson distribution of mean `r ≥ 0`. -/
def poisPMF (r : ℝ) (hr : 0 ≤ r) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (poisL r n), by
    have hs := poisL_hasSum r hr
    have h1 : ∑' n, ENNReal.ofReal (poisL r n) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => poisL_nonneg hr n) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one]
    rw [← h1]
    exact ENNReal.summable.hasSum⟩

def tPl (k : ℕ) : ℝ := 2 ^ (k + 1)

lemma tPl_pos (k : ℕ) : 0 < tPl k := by unfold tPl; positivity

lemma tPl_ge (k : ℕ) : 2 ≤ tPl k := by
  unfold tPl
  rw [pow_succ]
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  linarith

lemma tPl_lt (k : ℕ) : tPl k < tPl (k + 1) := by
  unfold tPl
  rw [pow_succ (2 : ℝ) (k + 1)]
  have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  linarith

lemma tPl_unb (T : ℝ) : ∃ k, T ≤ tPl k := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  unfold tPl
  rw [pow_succ]
  have : (0 : ℝ) < 2 ^ n := by positivity
  linarith

lemma one_le_tPl4 (k : ℕ) : (1 : ℝ) ≤ tPl k ^ 4 := by
  have h := tPl_ge k
  have h2 : (0 : ℝ) ≤ tPl k := by linarith
  nlinarith [mul_le_mul h h (by norm_num) h2, sq_nonneg (tPl k ^ 2 - 4)]

def rhoM0 (k : ℕ) : ℝ := 1 / tPl k ^ 2
def V0 (k : ℕ) : ℝ := tPl k ^ 4

lemma rhoM0_pos (k : ℕ) : 0 < rhoM0 k := by
  unfold rhoM0
  have := tPl_pos k
  positivity

lemma V0_pos (k : ℕ) : 0 < V0 k := by
  unfold V0
  exact pow_pos (tPl_pos k) 4

lemma one_le_V0 (k : ℕ) : 1 ≤ V0 k := one_le_tPl4 k

lemma V0_succ (k : ℕ) : V0 (k + 1) = 16 * V0 k := by
  unfold V0 tPl
  first
    | ring
    | (rw [pow_succ (2 : ℝ) (k + 1)]; ring)

lemma V0_lt (k : ℕ) : V0 k < V0 (k + 1) := by
  rw [V0_succ]
  have := V0_pos k
  linarith

lemma rhoM0_sq (k : ℕ) : rhoM0 k ^ 2 = 1 / tPl k ^ 4 := by
  unfold rhoM0
  ring

lemma dV0_pos (i : ℕ) : 0 < dV V0 i := by
  cases i with
  | zero =>
    have e : dV V0 0 = V0 0 := by first | rfl | simp [dV]
    rw [e]
    exact V0_pos 0
  | succ i =>
    have e : dV V0 (i + 1) = V0 (i + 1) - V0 i := by first | rfl | simp [dV]
    rw [e]
    have h1 := V0_succ i
    have h2 := V0_pos i
    linarith

lemma cast_m (k : ℕ) : (((2 ^ (k + 1)) ^ 4 + 1 : ℕ) : ℝ) = V0 k + 1 := by
  first
    | (unfold V0 tPl; push_cast; ring)
    | (unfold V0 tPl; push_cast)
    | simp [V0, tPl]

lemma scaling0 : ∃ a A : ℝ, 0 < a ∧ ∀ k,
    a ≤ rhoM0 k * tPl k ^ 2 ∧ rhoM0 k * tPl k ^ 2 ≤ A ∧
      a ≤ V0 k / tPl k ^ 4 ∧ V0 k / tPl k ^ 4 ≤ A := by
  refine ⟨1, 1, one_pos, fun k => ?_⟩
  have h1 : rhoM0 k * tPl k ^ 2 = 1 := by
    unfold rhoM0
    exact one_div_mul_cancel (pow_ne_zero 2 (tPl_pos k).ne')
  have h2 : V0 k / tPl k ^ 4 = 1 := by
    unfold V0
    exact div_self (pow_pos (tPl_pos k) 4).ne'
  rw [h1, h2]
  exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩

/-- Independent Poisson shell counts with the shell volumes of `V0`. -/
def Pw : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun i => (poisPMF (dV V0 i) (dV0_pos i).le).toMeasure)

lemma Pw_cyl (k : ℕ) (s : ℕ → ℕ) :
    Pw {ω | ∀ i ∈ Finset.range (k + 1), ω i = s i}
      = ENNReal.ofReal (∏ i ∈ Finset.range (k + 1), poisL (dV V0 i) (s i)) := by
  have hset : {ω : ℕ → ℕ | ∀ i ∈ Finset.range (k + 1), ω i = s i}
      = Set.pi (↑(Finset.range (k + 1)) : Set ℕ) (fun i => ({s i} : Set ℕ)) := by
    ext ω
    first
      | simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
      | simp [Set.mem_pi]
  rw [hset, ENNReal.ofReal_prod_of_nonneg (fun i _ => poisL_nonneg (dV0_pos i).le (s i))]
  unfold Pw
  rw [Measure.infinitePi_pi]
  all_goals try first
    | (intro i _; exact measurableSet_singleton _)
    | (intro i; exact measurableSet_singleton _)
  refine Finset.prod_congr rfl (fun i _ => ?_)
  first
    | exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
    | (rw [PMF.toMeasure_apply_singleton]; rfl)
    | (simp only [PMF.toMeasure_apply_singleton]; rfl)
    | simp [poisPMF]

lemma cyl_pos (k : ℕ) (s : ℕ → ℕ) :
    0 < Pw {ω | ∀ i ∈ Finset.range (k + 1), ω i = s i} := by
  rw [Pw_cyl]
  apply ENNReal.ofReal_pos.mpr
  apply Finset.prod_pos
  intro i _
  exact poisL_pos (dV0_pos i) (s i)

lemma cnt_succ (k : ℕ) (ω : ℕ → ℕ) : cnt (k + 1) ω = cnt k ω + ω (k + 1) := by
  unfold cnt
  exact Finset.sum_range_succ ω (k + 1)

lemma cnt_of_zero (k : ℕ) (ω : ℕ → ℕ) (h : ∀ i < k, ω i = 0) : cnt k ω = ω k := by
  unfold cnt
  rw [Finset.sum_range_succ]
  have h0 : ∑ i ∈ Finset.range k, ω i = 0 :=
    Finset.sum_eq_zero (fun i hi => h i (Finset.mem_range.mp hi))
  rw [h0, zero_add]

def sA (k : ℕ) (i : ℕ) : ℕ := if i = k then (2 ^ (k + 1)) ^ 4 + 1 else 0
def sB (k : ℕ) (i : ℕ) : ℕ := if i = k + 1 then (2 ^ (k + 1 + 1)) ^ 4 + 1 else 0

def W1 : World where
  t := tPl
  ht := tPl_pos
  htgrow := tPl_lt
  htunb := tPl_unb
  rhoM := rhoM0
  hrhoM := rhoM0_pos
  V := V0
  hV := V0_pos
  hVgrow := V0_lt
  scaling := scaling0
  P := Pw
  law := Pw_cyl
  rhoL := fun k ω => ((cnt k ω : ℝ) - V0 k) / V0 k

def W0 : World where
  t := tPl
  ht := tPl_pos
  htgrow := tPl_lt
  htunb := tPl_unb
  rhoM := rhoM0
  hrhoM := rhoM0_pos
  V := V0
  hV := V0_pos
  hVgrow := V0_lt
  scaling := scaling0
  P := Pw
  law := Pw_cyl
  rhoL := fun _ _ => 0

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨W1, 1, one_ne_zero, fun k => ?_, fun k => ?_, fun k => ⟨?_, ?_⟩⟩
  · exact ae_of_all _ (fun ω => by
      show ((cnt k ω : ℝ) - V0 k) / V0 k = 1 * (((cnt k ω : ℝ) - V0 k) / V0 k)
      ring)
  · show rhoM0 k ^ 2 / 100 ≤ 1 ^ 2 / V0 k ∧ 1 ^ 2 / V0 k ≤ 100 * rhoM0 k ^ 2
    have he : 1 ^ 2 / V0 k = rhoM0 k ^ 2 := by
      rw [rhoM0_sq, one_pow]
      first | rfl | (unfold V0; ring)
    have hx : 0 < rhoM0 k ^ 2 := pow_pos (rhoM0_pos k) 2
    rw [he]
    constructor <;> linarith
  · show 0 < Pw {ω | 0 < W1.rhoL k ω ∧ W1.rhoL (k + 1) ω < 0}
    have hsub : {ω : ℕ → ℕ | ∀ i ∈ Finset.range (k + 1 + 1), ω i = sA k i}
        ⊆ {ω | 0 < W1.rhoL k ω ∧ W1.rhoL (k + 1) ω < 0} := by
      intro ω hω
      have hω' : ∀ i ∈ Finset.range (k + 1 + 1), ω i = sA k i := hω
      have hv : ∀ i, i ≤ k + 1 → ω i = sA k i :=
        fun i hi => hω' i (Finset.mem_range.mpr (by omega))
      have hz : ∀ i < k, ω i = 0 := by
        intro i hi
        rw [hv i (by omega)]
        unfold sA
        exact if_neg (by omega)
      have hk : ω k = (2 ^ (k + 1)) ^ 4 + 1 := by
        rw [hv k (by omega)]
        unfold sA
        exact if_pos rfl
      have hk1 : ω (k + 1) = 0 := by
        rw [hv (k + 1) le_rfl]
        unfold sA
        exact if_neg (by omega)
      have c0 : cnt k ω = (2 ^ (k + 1)) ^ 4 + 1 := by
        rw [cnt_of_zero k ω hz, hk]
      have c1 : cnt (k + 1) ω = (2 ^ (k + 1)) ^ 4 + 1 := by
        rw [cnt_succ, c0, hk1, add_zero]
      show 0 < ((cnt k ω : ℝ) - V0 k) / V0 k ∧
        ((cnt (k + 1) ω : ℝ) - V0 (k + 1)) / V0 (k + 1) < 0
      rw [c0, c1, cast_m]
      have h1 := one_le_V0 k
      have h16 := V0_succ k
      have hp := V0_pos (k + 1)
      exact ⟨div_pos (by linarith) (V0_pos k), div_neg_of_neg_of_pos (by linarith) hp⟩
    exact lt_of_lt_of_le (cyl_pos (k + 1) (sA k)) (measure_mono hsub)
  · show 0 < Pw {ω | W1.rhoL k ω < 0 ∧ 0 < W1.rhoL (k + 1) ω}
    have hsub : {ω : ℕ → ℕ | ∀ i ∈ Finset.range (k + 1 + 1), ω i = sB k i}
        ⊆ {ω | W1.rhoL k ω < 0 ∧ 0 < W1.rhoL (k + 1) ω} := by
      intro ω hω
      have hω' : ∀ i ∈ Finset.range (k + 1 + 1), ω i = sB k i := hω
      have hv : ∀ i, i ≤ k + 1 → ω i = sB k i :=
        fun i hi => hω' i (Finset.mem_range.mpr (by omega))
      have hz : ∀ i < k + 1, ω i = 0 := by
        intro i hi
        rw [hv i (by omega)]
        unfold sB
        exact if_neg (by omega)
      have hk1 : ω (k + 1) = (2 ^ (k + 1 + 1)) ^ 4 + 1 := by
        rw [hv (k + 1) le_rfl]
        unfold sB
        exact if_pos rfl
      have c0 : cnt k ω = 0 := by
        rw [cnt_of_zero k ω (fun i hi => hz i (by omega)), hz k (by omega)]
      have c1 : cnt (k + 1) ω = (2 ^ (k + 1 + 1)) ^ 4 + 1 := by
        rw [cnt_of_zero (k + 1) ω hz, hk1]
      show ((cnt k ω : ℝ) - V0 k) / V0 k < 0 ∧
        0 < ((cnt (k + 1) ω : ℝ) - V0 (k + 1)) / V0 (k + 1)
      rw [c0, c1, Nat.cast_zero, cast_m]
      have hp0 := V0_pos k
      exact ⟨div_neg_of_neg_of_pos (by linarith) hp0,
        div_pos (by linarith) (V0_pos (k + 1))⟩
    exact lt_of_lt_of_le (cyl_pos (k + 1) (sB k)) (measure_mono hsub)

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨W0, ?_⟩
  rintro ⟨α, _, _, _, hsign⟩
  have h := (hsign 0).1
  have hle : W0.P {ω | 0 < W0.rhoL 0 ω ∧ W0.rhoL (0 + 1) ω < 0} ≤ W0.P ∅ :=
    measure_mono (fun ω hω => (lt_irrefl (0 : ℝ) hω.1).elim)
  rw [measure_empty] at hle
  exact lt_irrefl _ (lt_of_lt_of_le h hle)

-- @@ Stmt
open MeasureTheory

/-- There is a sign `s` such that, at every epoch, `s * rhoL` is almost surely bounded
below by `-10 * rhoM j * sqrt (V j)` for every epoch `j`, while `s * rhoL` exceeds any
real `C` with positive probability. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (∀ j k : ℕ, ∀ᵐ ω ∂w.P, -(10 * w.rhoM j * Real.sqrt (w.V j)) ≤ s * w.rhoL k ω) ∧
    (∀ k : ℕ, ∀ C : ℝ, 0 < w.P {ω | C < s * w.rhoL k ω})

-- @@ Proof
open MeasureTheory

def spike (k n : ℕ) (i : ℕ) : ℕ := if i = k then n else 0

lemma dVw_pos (w : World) (i : ℕ) : 0 < dV w.V i := by
  cases i with
  | zero =>
    have e : dV w.V 0 = w.V 0 := by first | rfl | simp [dV]
    rw [e]
    exact w.hV 0
  | succ i =>
    have e : dV w.V (i + 1) = w.V (i + 1) - w.V i := by first | rfl | simp [dV]
    rw [e]
    have := w.hVgrow i
    linarith

lemma alpha_le (w : World) (α : ℝ) (hα : α ≠ 0)
    (h2 : ∀ k, w.rhoM k ^ 2 / 100 ≤ α ^ 2 / w.V k ∧ α ^ 2 / w.V k ≤ 100 * w.rhoM k ^ 2)
    (j : ℕ) : |α| ≤ 10 * w.rhoM j * Real.sqrt (w.V j) := by
  have hVj := w.hV j
  have h2j := (h2 j).2
  have h2j' : α ^ 2 ≤ 100 * w.rhoM j ^ 2 * w.V j := by
    first
      | (rwa [div_le_iff₀ hVj] at h2j)
      | (rwa [div_le_iff hVj] at h2j)
  have hsq : Real.sqrt (w.V j) ^ 2 = w.V j := Real.sq_sqrt hVj.le
  have hB0 : 0 ≤ 10 * w.rhoM j * Real.sqrt (w.V j) :=
    mul_nonneg (mul_nonneg (by norm_num) (w.hrhoM j).le) (Real.sqrt_nonneg _)
  have hb : |α| ^ 2 ≤ (10 * w.rhoM j * Real.sqrt (w.V j)) ^ 2 := by
    have e2 : (10 * w.rhoM j * Real.sqrt (w.V j)) ^ 2
        = 100 * w.rhoM j ^ 2 * Real.sqrt (w.V j) ^ 2 := by ring
    rw [e2, hsq, sq_abs]
    exact h2j'
  have ha := abs_pos.mpr hα
  first
    | nlinarith [ha, hB0, hb]
    | exact abs_le_of_sq_le_sq hb hB0

lemma floor_part (w : World) (α s : ℝ) (hsα : s * α = |α|)
    (h1 : ∀ k, ∀ᵐ ω ∂w.P, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k))
    (hB : ∀ j, |α| ≤ 10 * w.rhoM j * Real.sqrt (w.V j)) (j k : ℕ) :
    ∀ᵐ ω ∂w.P, -(10 * w.rhoM j * Real.sqrt (w.V j)) ≤ s * w.rhoL k ω := by
  have hBj := hB j
  filter_upwards [h1 k] with ω hω
  rw [hω]
  have hV := w.hV k
  have hN : (0 : ℝ) ≤ (cnt k ω : ℝ) := Nat.cast_nonneg _
  have hx : -1 ≤ ((cnt k ω : ℝ) - w.V k) / w.V k := by
    first
      | (rw [le_div_iff₀ hV]; linarith)
      | (rw [le_div_iff hV]; linarith)
  have e : s * (α * (((cnt k ω : ℝ) - w.V k) / w.V k))
      = |α| * (((cnt k ω : ℝ) - w.V k) / w.V k) := by
    rw [← hsα]; ring
  rw [e]
  nlinarith [abs_nonneg α]

lemma unb_part (w : World) (α s : ℝ) (hα : α ≠ 0) (hsα : s * α = |α|)
    (h1 : ∀ k, ∀ᵐ ω ∂w.P, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k))
    (k : ℕ) (C : ℝ) : 0 < w.P {ω | C < s * w.rhoL k ω} := by
  have hV := w.hV k
  have hpos : 0 < |α| := abs_pos.mpr hα
  obtain ⟨n, hn⟩ := exists_nat_gt (w.V k + w.V k * |C| / |α|)
  have h4 : |α| * (w.V k * |C| / |α|) = w.V k * |C| := by
    first
      | (have hne : |α| ≠ 0 := hpos.ne'; field_simp)
      | (rw [mul_comm]; exact div_mul_cancel₀ _ hpos.ne')
  have h5 : C < |α| * (((n : ℝ) - w.V k) / w.V k) := by
    have e : |α| * (((n : ℝ) - w.V k) / w.V k) = (|α| * ((n : ℝ) - w.V k)) / w.V k := by
      ring
    have hm := mul_lt_mul_of_pos_left
      (show w.V k * |C| / |α| < (n : ℝ) - w.V k by linarith) hpos
    rw [h4] at hm
    have hCV : C * w.V k ≤ w.V k * |C| := by
      rw [mul_comm (w.V k)]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hV.le
    rw [e]
    first
      | (rw [lt_div_iff₀ hV]; exact lt_of_le_of_lt hCV hm)
      | (rw [lt_div_iff hV]; exact lt_of_le_of_lt hCV hm)
  have hcyl : w.P {ω | ∀ i ∈ Finset.range (k + 1), ω i = spike k n i}
      ≤ w.P {ω | C < |α| * (((cnt k ω : ℝ) - w.V k) / w.V k)} := by
    apply MeasureTheory.measure_mono
    intro ω hω
    have hω' : ∀ i ∈ Finset.range (k + 1), ω i = spike k n i := hω
    have hz : ∀ i < k, ω i = 0 := by
      intro i hi
      rw [hω' i (Finset.mem_range.mpr (by omega))]
      unfold spike
      exact if_neg (by omega)
    have hk : ω k = n := by
      rw [hω' k (Finset.mem_range.mpr (by omega))]
      unfold spike
      exact if_pos rfl
    have hc : cnt k ω = n := by rw [cnt_of_zero k ω hz, hk]
    show C < |α| * (((cnt k ω : ℝ) - w.V k) / w.V k)
    rw [hc]
    exact h5
  have hpcyl : 0 < w.P {ω | ∀ i ∈ Finset.range (k + 1), ω i = spike k n i} := by
    rw [w.law k (spike k n)]
    apply ENNReal.ofReal_pos.mpr
    apply Finset.prod_pos
    intro i _
    exact poisL_pos (dVw_pos w i) _
  have hN0 : w.P {ω | ¬ (w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k))} = 0 :=
    MeasureTheory.ae_iff.mp (h1 k)
  have hsub : w.P {ω | C < |α| * (((cnt k ω : ℝ) - w.V k) / w.V k)}
      ≤ w.P {ω | C < s * w.rhoL k ω} := by
    calc w.P {ω | C < |α| * (((cnt k ω : ℝ) - w.V k) / w.V k)}
        ≤ w.P ({ω | C < s * w.rhoL k ω}
            ∪ {ω | ¬ (w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k))}) := by
          apply MeasureTheory.measure_mono
          intro ω hω
          by_cases h : w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k)
          · apply Set.mem_union_left
            show C < s * w.rhoL k ω
            have hω' : C < |α| * (((cnt k ω : ℝ) - w.V k) / w.V k) := hω
            rw [h, ← mul_assoc, hsα]
            exact hω'
          · apply Set.mem_union_right
            exact h
      _ ≤ w.P {ω | C < s * w.rhoL k ω}
            + w.P {ω | ¬ (w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k))} :=
          MeasureTheory.measure_union_le _ _
      _ = w.P {ω | C < s * w.rhoL k ω} := by rw [hN0, add_zero]
  exact lt_of_lt_of_le hpcyl (hcyl.trans hsub)

lemma core (w : World) (α s : ℝ) (hα : α ≠ 0) (hs : s = 1 ∨ s = -1) (hsα : s * α = |α|)
    (h1 : ∀ k, ∀ᵐ ω ∂w.P, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k))
    (h2 : ∀ k, w.rhoM k ^ 2 / 100 ≤ α ^ 2 / w.V k ∧ α ^ 2 / w.V k ≤ 100 * w.rhoM k ^ 2) :
    Result w :=
  ⟨s, hs, fun j k => floor_part w α s hsα h1 (alpha_le w α hα h2) j k,
    fun k C => unb_part w α s hα hsα h1 k C⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α, hα, h1, h2, -⟩
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · exact core w α (-1) hα (Or.inr rfl) (by rw [abs_of_neg hneg]; ring) h1 h2
  · exact core w α 1 hα (Or.inl rfl) (by rw [abs_of_pos hpos]; ring) h1 h2

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨W0, ?_⟩
  rintro ⟨s, _, _, h⟩
  have h0 := h 0 0
  have hle : W0.P {ω | (0 : ℝ) < s * W0.rhoL 0 ω} ≤ W0.P ∅ :=
    MeasureTheory.measure_mono (fun ω hω => by
      have h' : (0 : ℝ) < s * 0 := hω
      rw [mul_zero] at h'
      exact (lt_irrefl _ h').elim)
  rw [MeasureTheory.measure_empty] at hle
  exact lt_irrefl _ (lt_of_lt_of_le h0 hle)
