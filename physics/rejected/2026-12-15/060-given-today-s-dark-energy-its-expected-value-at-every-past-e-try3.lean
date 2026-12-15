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

/-- The event that the dark-energy density takes the values `x i` at all epochs
`i` from `a` to `b`. -/
def Record (w : World) (a b : ℕ) (x : ℕ → ℝ) : Set (ℕ → ℕ) :=
  {ω | ∀ i, a ≤ i → i ≤ b → w.rhoL i ω = x i}

/-- Conditional mean of the dark-energy density at epoch `j`, given the event `E`. -/
def meanGiven (w : World) (j : ℕ) (E : Set (ℕ → ℕ)) : ℝ :=
  (∫ ω in E, w.rhoL j ω ∂w.P) / (w.P E).toReal

/-- For a past epoch `a`, a present epoch `k` and a future epoch `b`:
* given any attainable record from the present on, the mean past dark energy is exactly the
  present value;
* given any attainable record up to the present, the mean future dark energy is the present
  value times `V k / V b`;
* that factor is the squared ratio of ambient densities, up to at most `10^4` either way. -/
def Result (w : World) : Prop :=
  ∀ (a k b : ℕ) (x : ℕ → ℝ), a ≤ k → k ≤ b →
    (w.P (Record w k b x) ≠ 0 →
      Integrable (w.rhoL a) (w.P.restrict (Record w k b x)) ∧
        meanGiven w a (Record w k b x) = x k) ∧
    (w.P (Record w a k x) ≠ 0 →
      Integrable (w.rhoL b) (w.P.restrict (Record w a k x)) ∧
        meanGiven w b (Record w a k x) = w.V k / w.V b * x k) ∧
    ((w.rhoM b / w.rhoM k) ^ 2 / 10000 ≤ w.V k / w.V b ∧
      w.V k / w.V b ≤ 10000 * (w.rhoM b / w.rhoM k) ^ 2)

-- @@ Proof
open MeasureTheory

lemma dVw_pos (w : World) (i : ℕ) : 0 < dV w.V i := by
  cases i with
  | zero => exact w.hV 0
  | succ i => exact sub_pos.mpr (w.hVgrow i)

lemma sum_dV (V : ℕ → ℝ) (k : ℕ) : ∑ i ∈ Finset.range (k + 1), dV V i = V k := by
  induction k with
  | zero => simp [dV]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    show V k + (V (k + 1) - V k) = V (k + 1)
    ring

lemma finP (w : World) : IsFiniteMeasure w.P := by
  refine ⟨?_⟩
  have hcov : (Set.univ : Set (ℕ → ℕ)) ⊆ ⋃ n : ℕ, {ω : ℕ → ℕ | ω 0 = n} :=
    fun ω _ => Set.mem_iUnion.mpr ⟨ω 0, rfl⟩
  have hone : ∀ n : ℕ, w.P {ω : ℕ → ℕ | ω 0 = n}
      = poisPMF (dV w.V 0) (dVw_pos w 0).le n := by
    intro n
    have h := w.law 0 (fun _ => n)
    have hs : {ω : ℕ → ℕ | ∀ i ∈ Finset.range (0 + 1), ω i = n} = {ω : ℕ → ℕ | ω 0 = n} := by
      ext ω
      constructor
      · intro h
        have hh : ∀ i ∈ Finset.range (0 + 1), ω i = n := h
        exact hh 0 (Finset.mem_range.mpr (by omega))
      · intro h
        have hh : ω 0 = n := h
        show ∀ i ∈ Finset.range (0 + 1), ω i = n
        intro i hi
        have hi0 : i = 0 := by
          have := Finset.mem_range.mp hi
          omega
        rw [hi0]
        exact hh
    have hp : ∏ i ∈ Finset.range (0 + 1), poisL (dV w.V i) n = poisL (dV w.V 0) n := by
      simp
    rw [← hs]
    exact h.trans (congrArg ENNReal.ofReal hp)
  calc w.P Set.univ ≤ w.P (⋃ n : ℕ, {ω : ℕ → ℕ | ω 0 = n}) := measure_mono hcov
    _ ≤ ∑' n : ℕ, w.P {ω : ℕ → ℕ | ω 0 = n} := measure_iUnion_le _
    _ = ∑' n : ℕ, poisPMF (dV w.V 0) (dVw_pos w 0).le n := tsum_congr hone
    _ = 1 := PMF.tsum_coe _
    _ < ⊤ := ENNReal.one_lt_top

/-- The first `m + 1` shell counts. -/
def rst (m : ℕ) (ω : ℕ → ℕ) : Fin (m + 1) → ℕ := fun i => ω i

/-- Extend finitely many shell counts by zero. -/
def ext0 (m : ℕ) (s : Fin (m + 1) → ℕ) (i : ℕ) : ℕ :=
  if h : i < m + 1 then s ⟨i, h⟩ else 0

/-- Add one atom to shell `i0`. -/
def bump (m : ℕ) (i0 : Fin (m + 1)) (s : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  fun i => if i = i0 then s i + 1 else s i

lemma rst_meas (m : ℕ) : Measurable (rst m) := by
  first
    | exact measurable_pi_lambda _ (fun i => measurable_pi_apply (i : ℕ))
    | (unfold rst; fun_prop)

lemma ext0_of_lt {m : ℕ} {s : Fin (m + 1) → ℕ} {i : ℕ} (h : i < m + 1) :
    ext0 m s i = s ⟨i, h⟩ := dif_pos h

lemma ext0_coe {m : ℕ} (s : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    ext0 m s (i : ℕ) = s i := ext0_of_lt i.isLt

lemma bump_self {m : ℕ} (i0 : Fin (m + 1)) (s : Fin (m + 1) → ℕ) :
    bump m i0 s i0 = s i0 + 1 := if_pos rfl

lemma bump_ne {m : ℕ} {i0 i : Fin (m + 1)} (s : Fin (m + 1) → ℕ) (h : i ≠ i0) :
    bump m i0 s i = s i := if_neg h

lemma bump_inj (m : ℕ) (i0 : Fin (m + 1)) : Function.Injective (bump m i0) := by
  intro s s' h
  funext i
  have hi := congrFun h i
  by_cases e : i = i0
  · rw [e] at hi ⊢
    rw [bump_self, bump_self] at hi
    omega
  · rw [bump_ne s e, bump_ne s' e] at hi
    exact hi

lemma bump_range (m : ℕ) (i0 : Fin (m + 1)) (s : Fin (m + 1) → ℕ) (h0 : s i0 ≠ 0) :
    s ∈ Set.range (bump m i0) := by
  refine ⟨fun i => if i = i0 then s i - 1 else s i, ?_⟩
  funext i
  by_cases e : i = i0
  · rw [e, bump_self]
    show (if i0 = i0 then s i0 - 1 else s i0) + 1 = s i0
    rw [if_pos rfl]
    omega
  · rw [bump_ne _ e]
    exact if_neg e

lemma poisL_succ (r : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * poisL r (n + 1) = r * poisL r n := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos n).ne'
  unfold poisL
  rw [Nat.factorial_succ, pow_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  first
    | (rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero h1 h2) h2]; ring)
    | (field_simp; done)
    | (field_simp; ring)

/-- Probability of a configuration of the first `m + 1` shells. -/
def qw (w : World) (m : ℕ) (s : Fin (m + 1) → ℕ) : ENNReal :=
  ENNReal.ofReal (∏ i : Fin (m + 1), poisL (dV w.V (i : ℕ)) (s i))

lemma P_rst (w : World) (m : ℕ) (s : Fin (m + 1) → ℕ) :
    w.P (rst m ⁻¹' {s}) = qw w m s := by
  have hs : rst m ⁻¹' {s} = {ω : ℕ → ℕ | ∀ i ∈ Finset.range (m + 1), ω i = ext0 m s i} := by
    ext ω
    constructor
    · intro h
      have h' : rst m ω = s := h
      show ∀ i ∈ Finset.range (m + 1), ω i = ext0 m s i
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact (congrFun h' ⟨i, hi'⟩).trans (ext0_of_lt hi').symm
    · intro h
      have hh : ∀ i ∈ Finset.range (m + 1), ω i = ext0 m s i := h
      show rst m ω = s
      funext i
      exact (hh i (Finset.mem_range.mpr i.isLt)).trans (ext0_coe s i)
  have key : ∏ i : Fin (m + 1), poisL (dV w.V (i : ℕ)) (ext0 m s (i : ℕ))
      = ∏ i ∈ Finset.range (m + 1), poisL (dV w.V i) (ext0 m s i) :=
    Fin.prod_univ_eq_prod_range (fun i => poisL (dV w.V i) (ext0 m s i)) (m + 1)
  rw [hs, w.law m (ext0 m s)]
  exact congrArg ENNReal.ofReal
    (key.symm.trans (Finset.prod_congr rfl (fun i _ => by rw [ext0_coe])))

lemma q_bump_real (w : World) (m : ℕ) (i0 : Fin (m + 1)) (s : Fin (m + 1) → ℕ) :
    ((s i0 + 1 : ℕ) : ℝ) * ∏ i : Fin (m + 1), poisL (dV w.V (i : ℕ)) (bump m i0 s i)
      = dV w.V (i0 : ℕ) * ∏ i : Fin (m + 1), poisL (dV w.V (i : ℕ)) (s i) := by
  have h1 : ∏ i : Fin (m + 1), poisL (dV w.V (i : ℕ)) (bump m i0 s i)
      = poisL (dV w.V (i0 : ℕ)) (bump m i0 s i0)
        * ∏ i ∈ Finset.univ.erase i0, poisL (dV w.V (i : ℕ)) (bump m i0 s i) :=
    (Finset.mul_prod_erase Finset.univ
      (fun i : Fin (m + 1) => poisL (dV w.V (i : ℕ)) (bump m i0 s i))
      (Finset.mem_univ i0)).symm
  have h2 : ∏ i : Fin (m + 1), poisL (dV w.V (i : ℕ)) (s i)
      = poisL (dV w.V (i0 : ℕ)) (s i0)
        * ∏ i ∈ Finset.univ.erase i0, poisL (dV w.V (i : ℕ)) (s i) :=
    (Finset.mul_prod_erase Finset.univ
      (fun i : Fin (m + 1) => poisL (dV w.V (i : ℕ)) (s i))
      (Finset.mem_univ i0)).symm
  have h3 : ∏ i ∈ Finset.univ.erase i0, poisL (dV w.V (i : ℕ)) (bump m i0 s i)
      = ∏ i ∈ Finset.univ.erase i0, poisL (dV w.V (i : ℕ)) (s i) :=
    Finset.prod_congr rfl
      (fun i hi => by rw [bump_ne s (Finset.ne_of_mem_erase hi)])
  have h4 := poisL_succ (dV w.V (i0 : ℕ)) (s i0)
  rw [h1, h2, h3, bump_self]
  linear_combination
    (∏ i ∈ Finset.univ.erase i0, poisL (dV w.V (i : ℕ)) (s i)) * h4

lemma q_bump (w : World) (m : ℕ) (i0 : Fin (m + 1)) (s : Fin (m + 1) → ℕ) :
    ((bump m i0 s i0 : ℕ) : ENNReal) * qw w m (bump m i0 s)
      = ENNReal.ofReal (dV w.V (i0 : ℕ)) * qw w m s := by
  have hn : (0 : ℝ) ≤ ((s i0 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc : ((s i0 + 1 : ℕ) : ENNReal) = ENNReal.ofReal ((s i0 + 1 : ℕ) : ℝ) :=
    (ENNReal.ofReal_natCast _).symm
  unfold qw
  rw [bump_self, hc, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul (dVw_pos w i0).le,
    q_bump_real]

lemma lint_rst (w : World) (m : ℕ) (F : (Fin (m + 1) → ℕ) → ENNReal) :
    ∫⁻ ω, F (rst m ω) ∂w.P = ∑' s, F s * qw w m s := by
  calc ∫⁻ ω, F (rst m ω) ∂w.P = ∫⁻ s, F s ∂(w.P.map (rst m)) :=
        (lintegral_map (measurable_of_countable F) (rst_meas m)).symm
    _ = ∑' s, F s * (w.P.map (rst m)) {s} := lintegral_countable' F
    _ = ∑' s, F s * qw w m s := tsum_congr (fun s => by
        rw [Measure.map_apply (rst_meas m) (measurableSet_singleton s), P_rst])

/-- Adding one atom: the weighted sum over configurations shifts by one atom. -/
lemma mecke (w : World) (m : ℕ) (i0 : Fin (m + 1)) (G : (Fin (m + 1) → ℕ) → ENNReal) :
    ∫⁻ ω, ((ω (i0 : ℕ) : ℕ) : ENNReal) * G (rst m ω) ∂w.P
      = ENNReal.ofReal (dV w.V (i0 : ℕ)) * ∫⁻ ω, G (bump m i0 (rst m ω)) ∂w.P := by
  have hL : ∫⁻ ω, ((ω (i0 : ℕ) : ℕ) : ENNReal) * G (rst m ω) ∂w.P
      = ∑' s : Fin (m + 1) → ℕ, ((s i0 : ℕ) : ENNReal) * G s * qw w m s :=
    lint_rst w m (fun s => ((s i0 : ℕ) : ENNReal) * G s)
  have hR : ∫⁻ ω, G (bump m i0 (rst m ω)) ∂w.P
      = ∑' s : Fin (m + 1) → ℕ, G (bump m i0 s) * qw w m s :=
    lint_rst w m (fun s => G (bump m i0 s))
  have hsupp : Function.support
      (fun s : Fin (m + 1) → ℕ => ((s i0 : ℕ) : ENNReal) * G s * qw w m s)
      ⊆ Set.range (bump m i0) := by
    intro s hs
    have h0 : s i0 ≠ 0 := by
      intro h
      refine (Function.mem_support.mp hs) ?_
      show ((s i0 : ℕ) : ENNReal) * G s * qw w m s = 0
      simp [h]
    exact bump_range m i0 s h0
  have hT := (bump_inj m i0).tsum_eq hsupp
  rw [hL, hR, ← ENNReal.tsum_mul_left]
  refine hT.symm.trans (tsum_congr (fun s => ?_))
  show ((bump m i0 s i0 : ℕ) : ENNReal) * G (bump m i0 s) * qw w m (bump m i0 s)
    = ENNReal.ofReal (dV w.V (i0 : ℕ)) * (G (bump m i0 s) * qw w m s)
  calc ((bump m i0 s i0 : ℕ) : ENNReal) * G (bump m i0 s) * qw w m (bump m i0 s)
      = G (bump m i0 s) * (((bump m i0 s i0 : ℕ) : ENNReal) * qw w m (bump m i0 s)) := by
        ring
    _ = G (bump m i0 s) * (ENNReal.ofReal (dV w.V (i0 : ℕ)) * qw w m s) := by
        rw [q_bump]
    _ = ENNReal.ofReal (dV w.V (i0 : ℕ)) * (G (bump m i0 s) * qw w m s) := by
        ring

lemma pre_meas (m : ℕ) (S : Set (Fin (m + 1) → ℕ)) : MeasurableSet (rst m ⁻¹' S) :=
  rst_meas m (Set.to_countable S).measurableSet

lemma mecke_set (w : World) (m : ℕ) (i0 : Fin (m + 1)) (S : Set (Fin (m + 1) → ℕ)) :
    ∫⁻ ω in rst m ⁻¹' S, ((ω (i0 : ℕ) : ℕ) : ENNReal) ∂w.P
      = ENNReal.ofReal (dV w.V (i0 : ℕ)) * w.P (rst m ⁻¹' (bump m i0 ⁻¹' S)) := by
  classical
  have h := mecke w m i0 (S.indicator (fun _ => (1 : ENNReal)))
  have h1 : ∫⁻ ω, ((ω (i0 : ℕ) : ℕ) : ENNReal)
        * S.indicator (fun _ => (1 : ENNReal)) (rst m ω) ∂w.P
      = ∫⁻ ω in rst m ⁻¹' S, ((ω (i0 : ℕ) : ℕ) : ENNReal) ∂w.P := by
    rw [← lintegral_indicator (pre_meas m S)]
    refine lintegral_congr (fun ω => ?_)
    by_cases hω : rst m ω ∈ S
    · have e1 : S.indicator (fun _ => (1 : ENNReal)) (rst m ω) = 1 :=
        Set.indicator_of_mem hω _
      have e2 : (rst m ⁻¹' S).indicator (fun ω : ℕ → ℕ => ((ω (i0 : ℕ) : ℕ) : ENNReal)) ω
          = ((ω (i0 : ℕ) : ℕ) : ENNReal) :=
        Set.indicator_of_mem (show ω ∈ rst m ⁻¹' S from hω) _
      rw [e1, e2, mul_one]
    · have e1 : S.indicator (fun _ => (1 : ENNReal)) (rst m ω) = 0 :=
        Set.indicator_of_notMem hω _
      have e2 : (rst m ⁻¹' S).indicator (fun ω : ℕ → ℕ => ((ω (i0 : ℕ) : ℕ) : ENNReal)) ω
          = 0 :=
        Set.indicator_of_notMem (show ω ∉ rst m ⁻¹' S from hω) _
      rw [e1, e2, mul_zero]
  have h2 : ∫⁻ ω, S.indicator (fun _ => (1 : ENNReal)) (bump m i0 (rst m ω)) ∂w.P
      = w.P (rst m ⁻¹' (bump m i0 ⁻¹' S)) := by
    rw [← lintegral_indicator_one (pre_meas m (bump m i0 ⁻¹' S))]
    refine lintegral_congr (fun ω => ?_)
    by_cases hω : bump m i0 (rst m ω) ∈ S
    · have e1 : S.indicator (fun _ => (1 : ENNReal)) (bump m i0 (rst m ω)) = 1 :=
        Set.indicator_of_mem hω _
      have e2 : (rst m ⁻¹' (bump m i0 ⁻¹' S)).indicator (1 : (ℕ → ℕ) → ENNReal) ω = 1 :=
        Set.indicator_of_mem (show ω ∈ rst m ⁻¹' (bump m i0 ⁻¹' S) from hω) _
      exact e1.trans e2.symm
    · have e1 : S.indicator (fun _ => (1 : ENNReal)) (bump m i0 (rst m ω)) = 0 :=
        Set.indicator_of_notMem hω _
      have e2 : (rst m ⁻¹' (bump m i0 ⁻¹' S)).indicator (1 : (ℕ → ℕ) → ENNReal) ω = 0 :=
        Set.indicator_of_notMem (show ω ∉ rst m ⁻¹' (bump m i0 ⁻¹' S) from hω) _
      exact e1.trans e2.symm
  exact h1.symm.trans
    (h.trans (congrArg (fun z => ENNReal.ofReal (dV w.V (i0 : ℕ)) * z) h2))

lemma mecke_real (w : World) (m : ℕ) (i0 : Fin (m + 1)) (S : Set (Fin (m + 1) → ℕ)) :
    Integrable (fun ω : ℕ → ℕ => ((ω (i0 : ℕ) : ℕ) : ℝ)) (w.P.restrict (rst m ⁻¹' S)) ∧
    ∫ ω in rst m ⁻¹' S, ((ω (i0 : ℕ) : ℕ) : ℝ) ∂w.P
      = dV w.V (i0 : ℕ) * (w.P (rst m ⁻¹' (bump m i0 ⁻¹' S))).toReal := by
  haveI := finP w
  have hfm : Measurable (fun ω : ℕ → ℕ => ((ω (i0 : ℕ) : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply (i0 : ℕ))
  have hnn : 0 ≤ᵐ[w.P.restrict (rst m ⁻¹' S)]
      (fun ω : ℕ → ℕ => ((ω (i0 : ℕ) : ℕ) : ℝ)) :=
    ae_of_all _ (fun ω => show (0 : ℝ) ≤ ((ω (i0 : ℕ) : ℕ) : ℝ) from Nat.cast_nonneg _)
  have hL : ∫⁻ ω in rst m ⁻¹' S, ENNReal.ofReal ((ω (i0 : ℕ) : ℕ) : ℝ) ∂w.P
      = ENNReal.ofReal (dV w.V (i0 : ℕ)) * w.P (rst m ⁻¹' (bump m i0 ⁻¹' S)) :=
    (lintegral_congr (fun ω => ENNReal.ofReal_natCast _)).trans (mecke_set w m i0 S)
  have hlt : ENNReal.ofReal (dV w.V (i0 : ℕ)) * w.P (rst m ⁻¹' (bump m i0 ⁻¹' S)) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hfin : HasFiniteIntegral (fun ω : ℕ → ℕ => ((ω (i0 : ℕ) : ℕ) : ℝ))
      (w.P.restrict (rst m ⁻¹' S)) :=
    (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_of_eq_of_lt hL hlt)
  refine ⟨⟨hfm.aestronglyMeasurable, hfin⟩, ?_⟩
  have hI := integral_eq_lintegral_of_nonneg_ae hnn hfm.aestronglyMeasurable
  calc ∫ ω in rst m ⁻¹' S, ((ω (i0 : ℕ) : ℕ) : ℝ) ∂w.P
      = (∫⁻ ω in rst m ⁻¹' S, ENNReal.ofReal ((ω (i0 : ℕ) : ℕ) : ℝ) ∂w.P).toReal := hI
    _ = (ENNReal.ofReal (dV w.V (i0 : ℕ))
          * w.P (rst m ⁻¹' (bump m i0 ⁻¹' S))).toReal := by rw [hL]
    _ = dV w.V (i0 : ℕ) * (w.P (rst m ⁻¹' (bump m i0 ⁻¹' S))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (dVw_pos w i0).le]

lemma int_sum (μ : Measure (ℕ → ℕ)) (I : Finset ℕ) (f : ℕ → (ℕ → ℕ) → ℝ) (d : ℕ → ℝ)
    (p : ℝ) (h : ∀ i ∈ I, Integrable (f i) μ ∧ ∫ ω, f i ω ∂μ = d i * p) :
    Integrable (fun ω => ∑ i ∈ I, f i ω) μ ∧
      ∫ ω, ∑ i ∈ I, f i ω ∂μ = (∑ i ∈ I, d i) * p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨g1, g2⟩ := h a (Finset.mem_insert_self a I)
    have e : (fun ω => ∑ i ∈ insert a I, f i ω) = fun ω => f a ω + ∑ i ∈ I, f i ω :=
      funext (fun ω => Finset.sum_insert ha)
    constructor
    · rw [e]
      exact g1.add h1
    · rw [e, integral_add g1 h1, g2, h2, Finset.sum_insert ha]
      ring

lemma cnt_ext {m l : ℕ} (h : l ≤ m) (ω : ℕ → ℕ) :
    cnt l (ext0 m (rst m ω)) = cnt l ω := by
  unfold cnt
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < m + 1 := by
    have := Finset.mem_range.mp hi
    omega
  exact ext0_of_lt hi'

lemma ext0_bump_ne {m : ℕ} (i0 : Fin (m + 1)) (s : Fin (m + 1) → ℕ) {l : ℕ}
    (hl : l ≠ (i0 : ℕ)) : ext0 m (bump m i0 s) l = ext0 m s l := by
  by_cases h : l < m + 1
  · have hne : (⟨l, h⟩ : Fin (m + 1)) ≠ i0 := fun e => hl (congrArg Fin.val e)
    exact (ext0_of_lt h).trans ((bump_ne s hne).trans (ext0_of_lt h).symm)
  · have e1 : ext0 m (bump m i0 s) l = 0 := dif_neg h
    have e2 : ext0 m s l = 0 := dif_neg h
    rw [e1, e2]

lemma cnt_bump_le {m : ℕ} (i0 : Fin (m + 1)) (s : Fin (m + 1) → ℕ) {l : ℕ}
    (h : (i0 : ℕ) ≤ l) :
    cnt l (ext0 m (bump m i0 s)) = cnt l (ext0 m s) + 1 := by
  have hm : (i0 : ℕ) ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
  have h1 := Finset.add_sum_erase (Finset.range (l + 1)) (ext0 m (bump m i0 s)) hm
  have h2 := Finset.add_sum_erase (Finset.range (l + 1)) (ext0 m s) hm
  have h3 : ∑ x ∈ (Finset.range (l + 1)).erase (i0 : ℕ), ext0 m (bump m i0 s) x
      = ∑ x ∈ (Finset.range (l + 1)).erase (i0 : ℕ), ext0 m s x :=
    Finset.sum_congr rfl (fun x hx => ext0_bump_ne i0 s (Finset.ne_of_mem_erase hx))
  have h4 : ext0 m (bump m i0 s) (i0 : ℕ) = ext0 m s (i0 : ℕ) + 1 := by
    rw [ext0_coe, ext0_coe, bump_self]
  unfold cnt
  first
    | (rw [← h1, ← h2, h3, h4]; ring)
    | omega

lemma cnt_bump_gt {m : ℕ} (i0 : Fin (m + 1)) (s : Fin (m + 1) → ℕ) {l : ℕ}
    (h : l < (i0 : ℕ)) :
    cnt l (ext0 m (bump m i0 s)) = cnt l (ext0 m s) := by
  unfold cnt
  refine Finset.sum_congr rfl (fun x hx => ext0_bump_ne i0 s ?_)
  have := Finset.mem_range.mp hx
  omega

/-- Histories with the same atom counts as `ω0` at epochs `a` to `b`. -/
def CE (a b : ℕ) (ω0 : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {ω | ∀ l, a ≤ l → l ≤ b → cnt l ω = cnt l ω0}

/-- Histories with exactly one atom fewer than `ω0` at epochs `a` to `b`. -/
def CEs (a b : ℕ) (ω0 : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {ω | ∀ l, a ≤ l → l ≤ b → cnt l ω + 1 = cnt l ω0}

/-- The finite configurations that realise `CE`. -/
def CF (m a b : ℕ) (ω0 : ℕ → ℕ) : Set (Fin (m + 1) → ℕ) :=
  {s | ∀ l, a ≤ l → l ≤ b → cnt l (ext0 m s) = cnt l ω0}

lemma CE_eq {m a b : ℕ} (hm : b ≤ m) (ω0 : ℕ → ℕ) :
    rst m ⁻¹' (CF m a b ω0) = CE a b ω0 := by
  ext ω
  constructor
  · intro h
    have hh : ∀ l, a ≤ l → l ≤ b → cnt l (ext0 m (rst m ω)) = cnt l ω0 := h
    show ∀ l, a ≤ l → l ≤ b → cnt l ω = cnt l ω0
    intro l h1 h2
    exact (cnt_ext (h2.trans hm) ω).symm.trans (hh l h1 h2)
  · intro h
    have hh : ∀ l, a ≤ l → l ≤ b → cnt l ω = cnt l ω0 := h
    show ∀ l, a ≤ l → l ≤ b → cnt l (ext0 m (rst m ω)) = cnt l ω0
    intro l h1 h2
    exact (cnt_ext (h2.trans hm) ω).trans (hh l h1 h2)

lemma CE_meas (a b : ℕ) (ω0 : ℕ → ℕ) : MeasurableSet (CE a b ω0) := by
  rw [← CE_eq (le_refl b) ω0]
  exact pre_meas b _

lemma back_shell (w : World) (ω0 : ℕ → ℕ) (i k b : ℕ) (hi : i ≤ k) (hb : k ≤ b) :
    Integrable (fun ω : ℕ → ℕ => ((ω i : ℕ) : ℝ)) (w.P.restrict (CE k b ω0)) ∧
    ∫ ω in CE k b ω0, ((ω i : ℕ) : ℝ) ∂w.P
      = dV w.V i * (w.P (CEs k b ω0)).toReal := by
  have hi' : i < b + 1 := by omega
  have hE : rst b ⁻¹' (bump b ⟨i, hi'⟩ ⁻¹' (CF b k b ω0)) = CEs k b ω0 := by
    have key : ∀ (ω : ℕ → ℕ) (l : ℕ), k ≤ l → l ≤ b →
        cnt l (ext0 b (bump b ⟨i, hi'⟩ (rst b ω))) = cnt l ω + 1 := by
      intro ω l h1 h2
      have hil : ((⟨i, hi'⟩ : Fin (b + 1)) : ℕ) ≤ l := hi.trans h1
      rw [cnt_bump_le ⟨i, hi'⟩ (rst b ω) hil, cnt_ext h2 ω]
    ext ω
    constructor
    · intro h
      have hh : ∀ l, k ≤ l → l ≤ b →
        cnt l (ext0 b (bump b ⟨i, hi'⟩ (rst b ω))) = cnt l ω0 := h
      show ∀ l, k ≤ l → l ≤ b → cnt l ω + 1 = cnt l ω0
      intro l h1 h2
      exact (key ω l h1 h2).symm.trans (hh l h1 h2)
    · intro h
      have hh : ∀ l, k ≤ l → l ≤ b → cnt l ω + 1 = cnt l ω0 := h
      show ∀ l, k ≤ l → l ≤ b →
        cnt l (ext0 b (bump b ⟨i, hi'⟩ (rst b ω))) = cnt l ω0
      intro l h1 h2
      exact (key ω l h1 h2).trans (hh l h1 h2)
  have h := mecke_real w b ⟨i, hi'⟩ (CF b k b ω0)
  rw [hE, CE_eq (le_refl b) ω0] at h
  exact h

lemma fwd_shell (w : World) (ω0 : ℕ → ℕ) (a k i : ℕ) (hi : k < i) :
    Integrable (fun ω : ℕ → ℕ => ((ω i : ℕ) : ℝ)) (w.P.restrict (CE a k ω0)) ∧
    ∫ ω in CE a k ω0, ((ω i : ℕ) : ℝ) ∂w.P
      = dV w.V i * (w.P (CE a k ω0)).toReal := by
  have hi' : i < i + 1 := by omega
  have hE : rst i ⁻¹' (bump i ⟨i, hi'⟩ ⁻¹' (CF i a k ω0)) = CE a k ω0 := by
    have key : ∀ (ω : ℕ → ℕ) (l : ℕ), l ≤ k →
        cnt l (ext0 i (bump i ⟨i, hi'⟩ (rst i ω))) = cnt l ω := by
      intro ω l h2
      have hil : l < ((⟨i, hi'⟩ : Fin (i + 1)) : ℕ) := lt_of_le_of_lt h2 hi
      rw [cnt_bump_gt ⟨i, hi'⟩ (rst i ω) hil, cnt_ext (h2.trans hi.le) ω]
    ext ω
    constructor
    · intro h
      have hh : ∀ l, a ≤ l → l ≤ k →
        cnt l (ext0 i (bump i ⟨i, hi'⟩ (rst i ω))) = cnt l ω0 := h
      show ∀ l, a ≤ l → l ≤ k → cnt l ω = cnt l ω0
      intro l h1 h2
      exact (key ω l h2).symm.trans (hh l h1 h2)
    · intro h
      have hh : ∀ l, a ≤ l → l ≤ k → cnt l ω = cnt l ω0 := h
      show ∀ l, a ≤ l → l ≤ k →
        cnt l (ext0 i (bump i ⟨i, hi'⟩ (rst i ω))) = cnt l ω0
      intro l h1 h2
      exact (key ω l h2).trans (hh l h1 h2)
  have h := mecke_real w i ⟨i, hi'⟩ (CF i a k ω0)
  rw [hE, CE_eq hi.le ω0] at h
  exact h

lemma cst_int (w : World) (E : Set (ℕ → ℕ)) (v : ℝ) :
    ∫ _ω in E, v ∂w.P = v * (w.P E).toReal := by
  rw [integral_const]
  first
    | (simp only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ]; ring)
    | simp [Measure.real, mul_comm]
    | simp [mul_comm]

lemma cnt_const_int (w : World) (E : Set (ℕ → ℕ)) (hE : MeasurableSet E) (j c : ℕ)
    (h : ∀ ω ∈ E, cnt j ω = c) :
    Integrable (fun ω : ℕ → ℕ => ((cnt j ω : ℕ) : ℝ)) (w.P.restrict E) ∧
    ∫ ω in E, ((cnt j ω : ℕ) : ℝ) ∂w.P = (c : ℝ) * (w.P E).toReal := by
  haveI := finP w
  have hae : ∀ᵐ ω ∂(w.P.restrict E), ((cnt j ω : ℕ) : ℝ) = (c : ℝ) :=
    ae_restrict_of_forall_mem hE (fun ω hω => by rw [h ω hω])
  have hae' : (fun _ : ℕ → ℕ => (c : ℝ)) =ᵐ[w.P.restrict E]
      (fun ω : ℕ → ℕ => ((cnt j ω : ℕ) : ℝ)) := by
    filter_upwards [hae] with ω h
    exact h.symm
  exact ⟨(integrable_const (c : ℝ)).congr hae',
    (integral_congr_ae hae).trans (cst_int w E (c : ℝ))⟩

lemma back_core (w : World) (ω0 : ℕ → ℕ) (a k b : ℕ) (ha : a ≤ k) (hb : k ≤ b) :
    Integrable (fun ω : ℕ → ℕ => ((cnt a ω : ℕ) : ℝ)) (w.P.restrict (CE k b ω0)) ∧
    ∫ ω in CE k b ω0, ((cnt a ω : ℕ) : ℝ) ∂w.P
      = w.V a * ((cnt k ω0 : ℝ) * (w.P (CE k b ω0)).toReal / w.V k) := by
  have hs : ∀ j, j ≤ k →
      Integrable (fun ω : ℕ → ℕ => ((cnt j ω : ℕ) : ℝ)) (w.P.restrict (CE k b ω0)) ∧
      ∫ ω in CE k b ω0, ((cnt j ω : ℕ) : ℝ) ∂w.P
        = w.V j * (w.P (CEs k b ω0)).toReal := by
    intro j hj
    have h := int_sum (w.P.restrict (CE k b ω0)) (Finset.range (j + 1))
      (fun i ω => ((ω i : ℕ) : ℝ)) (dV w.V) (w.P (CEs k b ω0)).toReal
      (fun i hi => back_shell w ω0 i k b
        (by have := Finset.mem_range.mp hi; omega) hb)
    rw [sum_dV] at h
    have e : (fun ω : ℕ → ℕ => ((cnt j ω : ℕ) : ℝ))
        = fun ω => ∑ i ∈ Finset.range (j + 1), ((ω i : ℕ) : ℝ) :=
      funext (fun ω => by
        unfold cnt
        exact Nat.cast_sum _ _)
    rw [e]
    exact h
  have hc := (cnt_const_int w (CE k b ω0) (CE_meas k b ω0) k (cnt k ω0)
    (fun ω hω => hω k le_rfl hb)).2
  have hk := (hs k le_rfl).2
  have hp : (w.P (CEs k b ω0)).toReal
      = (cnt k ω0 : ℝ) * (w.P (CE k b ω0)).toReal / w.V k := by
    refine eq_div_of_mul_eq (w.hV k).ne' ?_
    rw [mul_comm]
    exact hk.symm.trans hc
  refine ⟨(hs a ha).1, ?_⟩
  rw [(hs a ha).2, hp]

lemma fwd_aux (w : World) (ω0 : ℕ → ℕ) (a k : ℕ) (ha : a ≤ k) (d : ℕ) :
    Integrable (fun ω : ℕ → ℕ => ((cnt (k + d) ω : ℕ) : ℝ)) (w.P.restrict (CE a k ω0)) ∧
    ∫ ω in CE a k ω0, ((cnt (k + d) ω : ℕ) : ℝ) ∂w.P
      = ((cnt k ω0 : ℝ) + (w.V (k + d) - w.V k)) * (w.P (CE a k ω0)).toReal := by
  induction d with
  | zero =>
    have hb := cnt_const_int w (CE a k ω0) (CE_meas a k ω0) k (cnt k ω0)
      (fun ω hω => hω k ha le_rfl)
    refine ⟨hb.1, hb.2.trans ?_⟩
    show (cnt k ω0 : ℝ) * (w.P (CE a k ω0)).toReal
      = ((cnt k ω0 : ℝ) + (w.V k - w.V k)) * (w.P (CE a k ω0)).toReal
    ring
  | succ d ih =>
    have sh := fwd_shell w ω0 a k (k + d + 1) (by omega)
    have e : (fun ω : ℕ → ℕ => ((cnt (k + (d + 1)) ω : ℕ) : ℝ))
        = fun ω => ((cnt (k + d) ω : ℕ) : ℝ) + ((ω (k + d + 1) : ℕ) : ℝ) :=
      funext (fun ω => by
        have h := cnt_succ (k + d) ω
        show ((cnt (k + d + 1) ω : ℕ) : ℝ) = _
        rw [h, Nat.cast_add])
    constructor
    · rw [e]
      exact ih.1.add sh.1
    · rw [e, integral_add ih.1 sh.1, ih.2, sh.2]
      show ((cnt k ω0 : ℝ) + (w.V (k + d) - w.V k)) * (w.P (CE a k ω0)).toReal
          + (w.V (k + d + 1) - w.V (k + d)) * (w.P (CE a k ω0)).toReal
        = ((cnt k ω0 : ℝ) + (w.V (k + d + 1) - w.V k)) * (w.P (CE a k ω0)).toReal
      ring

lemma fwd_core (w : World) (ω0 : ℕ → ℕ) (a k b : ℕ) (ha : a ≤ k) (hb : k ≤ b) :
    Integrable (fun ω : ℕ → ℕ => ((cnt b ω : ℕ) : ℝ)) (w.P.restrict (CE a k ω0)) ∧
    ∫ ω in CE a k ω0, ((cnt b ω : ℕ) : ℝ) ∂w.P
      = ((cnt k ω0 : ℝ) + (w.V b - w.V k)) * (w.P (CE a k ω0)).toReal := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact fwd_aux w ω0 a k ha d

lemma rho_int (w : World) (α : ℝ)
    (h1 : ∀ k, ∀ᵐ ω ∂w.P, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k))
    (E : Set (ℕ → ℕ)) (j : ℕ) (Q : ℝ)
    (hI : Integrable (fun ω : ℕ → ℕ => ((cnt j ω : ℕ) : ℝ)) (w.P.restrict E))
    (hQ : ∫ ω in E, ((cnt j ω : ℕ) : ℝ) ∂w.P = Q) :
    Integrable (w.rhoL j) (w.P.restrict E) ∧
    ∫ ω in E, w.rhoL j ω ∂w.P = α * ((Q - w.V j * (w.P E).toReal) / w.V j) := by
  haveI := finP w
  have hae : ∀ᵐ ω ∂(w.P.restrict E),
      w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j) := ae_restrict_of_ae (h1 j)
  have hae' : (fun ω : ℕ → ℕ => α * (((cnt j ω : ℝ) - w.V j) / w.V j))
      =ᵐ[w.P.restrict E] w.rhoL j := by
    filter_upwards [hae] with ω h
    exact h.symm
  have hc : Integrable (fun _ : ℕ → ℕ => w.V j) (w.P.restrict E) := integrable_const _
  have hi : Integrable (fun ω : ℕ → ℕ => α * (((cnt j ω : ℝ) - w.V j) / w.V j))
      (w.P.restrict E) := ((hI.sub hc).div_const (w.V j)).const_mul α
  refine ⟨hi.congr hae', ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, integral_div, integral_sub hI hc, hQ,
    cst_int]

lemma cnt_cancel {α v : ℝ} (hα : α ≠ 0) (hv : 0 < v) {m n : ℕ}
    (h : α * (((m : ℝ) - v) / v) = α * (((n : ℝ) - v) / v)) : m = n := by
  have h1 := mul_left_cancel₀ hα h
  have h2 : (m : ℝ) - v = (n : ℝ) - v := (div_left_inj' hv.ne').mp h1
  have h3 : (m : ℝ) = (n : ℝ) := by linarith
  exact_mod_cast h3

lemma record_ae (w : World) (α : ℝ) (hα : α ≠ 0)
    (h1 : ∀ k, ∀ᵐ ω ∂w.P, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k))
    (a b : ℕ) (x : ℕ → ℝ) (hne : w.P (Record w a b x) ≠ 0) :
    ∃ ω0 : ℕ → ℕ,
      (∀ i, a ≤ i → i ≤ b → x i = α * (((cnt i ω0 : ℝ) - w.V i) / w.V i)) ∧
      Record w a b x =ᵐ[w.P] CE a b ω0 := by
  have A : ∀ᵐ ω ∂w.P, ∀ k, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k) :=
    ae_all_iff.mpr h1
  have hex : ∃ ω0 : ℕ → ℕ, ω0 ∈ Record w a b x ∧
      ∀ k, w.rhoL k ω0 = α * (((cnt k ω0 : ℝ) - w.V k) / w.V k) := by
    by_contra hcon
    apply hne
    have hsub : Record w a b x ⊆
        {ω | ¬ ∀ k, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k)} :=
      fun ω h hg => hcon ⟨ω, h, hg⟩
    exact measure_mono_null hsub (ae_iff.mp A)
  obtain ⟨ω0, hR, hg⟩ := hex
  have hR' : ∀ i, a ≤ i → i ≤ b → w.rhoL i ω0 = x i := hR
  have hx : ∀ i, a ≤ i → i ≤ b → x i = α * (((cnt i ω0 : ℝ) - w.V i) / w.V i) :=
    fun i ha hb => (hR' i ha hb).symm.trans (hg i)
  refine ⟨ω0, hx, Filter.eventuallyEq_set.mpr (A.mono (fun ω hω => ⟨?_, ?_⟩))⟩
  · intro h
    have hh : ∀ i, a ≤ i → i ≤ b → w.rhoL i ω = x i := h
    show ∀ l, a ≤ l → l ≤ b → cnt l ω = cnt l ω0
    intro i ha hb
    exact cnt_cancel hα (w.hV i) ((hω i).symm.trans ((hh i ha hb).trans (hx i ha hb)))
  · intro h
    have hh : ∀ l, a ≤ l → l ≤ b → cnt l ω = cnt l ω0 := h
    show ∀ i, a ≤ i → i ≤ b → w.rhoL i ω = x i
    intro i ha hb
    have hc := hω i
    rw [hh i ha hb] at hc
    exact hc.trans (hx i ha hb).symm

lemma alg1 {α A K c p : ℝ} (hA : A ≠ 0) (hK : K ≠ 0) (hp : p ≠ 0) :
    α * ((A * (c * p / K) - A * p) / A) / p = α * ((c - K) / K) := by
  first
    | (field_simp; done)
    | (field_simp; ring)

lemma alg2 {α B K c p : ℝ} (hB : B ≠ 0) (hK : K ≠ 0) (hp : p ≠ 0) :
    α * (((c + (B - K)) * p - B * p) / B) / p = K / B * (α * ((c - K) / K)) := by
  have e : (c + (B - K)) * p - B * p = (c - K) * p := by ring
  rw [e]
  first
    | (field_simp; done)
    | (field_simp; ring)

lemma alg3 {s u v r q : ℝ} (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) (hq : 0 < q)
    (h1 : q ^ 2 / 100 ≤ s / v) (h2 : s / u ≤ 100 * r ^ 2)
    (h3 : s / v ≤ 100 * q ^ 2) (h4 : r ^ 2 / 100 ≤ s / u) :
    (q / r) ^ 2 / 10000 ≤ u / v ∧ u / v ≤ 10000 * (q / r) ^ 2 := by
  have e : u / v = (s / v) / (s / u) := by
    first
      | (rw [div_div_div_eq, mul_comm s u, mul_div_mul_right _ _ hs.ne']; done)
      | (field_simp; done)
      | (field_simp; ring)
  have e2 : (q / r) ^ 2 / 10000 = (q ^ 2 / 100) / (100 * r ^ 2) := by
    first
      | (ring; done)
      | (field_simp; norm_num; done)
      | (field_simp; ring)
  have e3 : 10000 * (q / r) ^ 2 = (100 * q ^ 2) / (r ^ 2 / 100) := by
    first
      | (ring; done)
      | (field_simp; norm_num; done)
      | (field_simp; ring)
  have hsv : 0 < s / v := div_pos hs hv
  have hsu : 0 < s / u := div_pos hs hu
  have hq2 : 0 ≤ 100 * q ^ 2 := by positivity
  have hr2 : 0 < r ^ 2 / 100 := by positivity
  constructor
  · rw [e, e2]
    exact div_le_div₀ hsv.le h1 hsu h2
  · rw [e, e3]
    exact div_le_div₀ hq2 h3 hr2 h4

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp
  obtain ⟨α, hα, h1, h2, _⟩ := hyp
  haveI := finP w
  intro a k b x hak hkb
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    obtain ⟨ω0, hx, hE⟩ := record_ae w α hα h1 k b x hne
    have hne' : w.P (CE k b ω0) ≠ 0 := by
      rw [← measure_congr hE]
      exact hne
    have hp : (w.P (CE k b ω0)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hne', measure_ne_top _ _⟩
    obtain ⟨g1, g2⟩ := back_core w ω0 a k b hak hkb
    obtain ⟨r1, r2⟩ := rho_int w α h1 (CE k b ω0) a _ g1 g2
    unfold meanGiven
    rw [Measure.restrict_congr_set hE, measure_congr hE]
    refine ⟨r1, ?_⟩
    rw [r2, hx k le_rfl hkb]
    exact alg1 (w.hV a).ne' (w.hV k).ne' hp
  · intro hne
    obtain ⟨ω0, hx, hE⟩ := record_ae w α hα h1 a k x hne
    have hne' : w.P (CE a k ω0) ≠ 0 := by
      rw [← measure_congr hE]
      exact hne
    have hp : (w.P (CE a k ω0)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hne', measure_ne_top _ _⟩
    obtain ⟨g1, g2⟩ := fwd_core w ω0 a k b hak hkb
    obtain ⟨r1, r2⟩ := rho_int w α h1 (CE a k ω0) b _ g1 g2
    unfold meanGiven
    rw [Measure.restrict_congr_set hE, measure_congr hE]
    refine ⟨r1, ?_⟩
    rw [r2, hx k hak le_rfl]
    exact alg2 (w.hV b).ne' (w.hV k).ne' hp
  · have hs : 0 < α ^ 2 := by positivity
    exact alg3 hs (w.hV k) (w.hV b) (w.hrhoM k) (w.hrhoM b)
      (h2 b).1 (h2 k).2 (h2 b).2 (h2 k).1

/-- Dark energy that has the size of the ambient density and alternates in sign, but is
not the fluctuation of the atom count. -/
def Walt : World where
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
  rhoL := fun k _ => (-1 : ℝ) ^ k * rhoM0 k

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨Walt, fun hR => ?_⟩
  haveI := finP Walt
  let x : ℕ → ℝ := fun i => (-1 : ℝ) ^ i * rhoM0 i
  have hsub : {ω : ℕ → ℕ | ∀ i ∈ Finset.range (0 + 1), ω i = (fun _ : ℕ => 0) i}
      ⊆ Record Walt 1 1 x := by
    intro ω _
    show ∀ i, 1 ≤ i → i ≤ 1 → Walt.rhoL i ω = x i
    intro i _ _
    rfl
  have h0 : 0 < Pw (Record Walt 1 1 x) :=
    lt_of_lt_of_le (cyl_pos 0 (fun _ => 0)) (measure_mono hsub)
  have hne : Walt.P (Record Walt 1 1 x) ≠ 0 := h0.ne'
  have hp : (Walt.P (Record Walt 1 1 x)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hne, measure_ne_top _ _⟩
  have h := ((hR 0 1 1 x (Nat.zero_le 1) le_rfl).1 hne).2
  have hz : meanGiven Walt 0 (Record Walt 1 1 x) = rhoM0 0 := by
    have hv : ∀ ω, Walt.rhoL 0 ω = rhoM0 0 := by
      intro ω
      show (-1 : ℝ) ^ 0 * rhoM0 0 = rhoM0 0
      rw [pow_zero, one_mul]
    have hint : ∫ ω in Record Walt 1 1 x, Walt.rhoL 0 ω ∂Walt.P
        = rhoM0 0 * (Walt.P (Record Walt 1 1 x)).toReal :=
      (integral_congr_ae (ae_of_all _ hv)).trans (cst_int Walt _ _)
    unfold meanGiven
    rw [hint]
    exact mul_div_cancel_right₀ _ hp
  have h' : rhoM0 0 = (-1 : ℝ) ^ 1 * rhoM0 1 := hz.symm.trans h
  rw [pow_one] at h'
  have p0 := rhoM0_pos 0
  have p1 := rhoM0_pos 1
  linarith
