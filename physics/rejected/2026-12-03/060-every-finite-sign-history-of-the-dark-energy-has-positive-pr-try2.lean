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

def Result (w : World) : Prop :=
  ∀ (k : ℕ) (σ : ℕ → Bool), 0 < w.P {ω | ∀ j ≤ k,
    (σ j = true → 0 < w.rhoL j ω) ∧ (σ j = false → w.rhoL j ω < 0)}

-- @@ Proof
open MeasureTheory

def prevM (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => m j

def tgt (m : ℕ → ℕ) (τ : ℕ → Bool) (j : ℕ) : ℕ := if τ j then m j else prevM m j

def shl (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | j + 1 => N (j + 1) - N j

def fl (α : ℝ) (b : Bool) : Bool := if 0 < α then b else !b

def tau (α : ℝ) (σ : ℕ → Bool) (j : ℕ) : Bool := fl α (σ j)

lemma prevM_zero (m : ℕ → ℕ) : prevM m 0 = 0 := by first | rfl | simp [prevM]

lemma prevM_succ (m : ℕ → ℕ) (j : ℕ) : prevM m (j + 1) = m j := by
  first | rfl | simp [prevM]

lemma dV_pos (w : World) (i : ℕ) : 0 < dV w.V i := by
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

lemma frac_pos_of_lt {N V : ℝ} (hV : 0 < V) (h : V < N) : 0 < (N - V) / V :=
  div_pos (by linarith) hV

lemma frac_neg_of_lt {N V : ℝ} (hV : 0 < V) (h : N < V) : (N - V) / V < 0 :=
  div_neg_of_neg_of_pos (by linarith) hV

lemma lt_of_frac_pos {N V : ℝ} (hV : 0 < V) (h : 0 < (N - V) / V) : V < N := by
  have e : (N - V) / V * V = N - V := by
    first | exact div_mul_cancel₀ (N - V) hV.ne' | (have hV' := hV.ne'; field_simp)
  have := mul_pos h hV
  linarith

lemma lt_of_frac_neg {N V : ℝ} (hV : 0 < V) (h : (N - V) / V < 0) : N < V := by
  have e : (N - V) / V * V = N - V := by
    first | exact div_mul_cancel₀ (N - V) hV.ne' | (have hV' := hV.ne'; field_simp)
  have := mul_neg_of_neg_of_pos h hV
  linarith

lemma sq_mul_pos_aux {α : ℝ} (hα : α ≠ 0) : 0 < α * α := by
  rcases lt_or_gt_of_ne hα with h | h
  · exact mul_pos_of_neg_of_neg h h
  · exact mul_pos h h

lemma pos_of_sq_mul {α x : ℝ} (hα : α ≠ 0) (h : 0 < α * (α * x)) : 0 < x := by
  have h2 := sq_mul_pos_aux hα
  have e : α * (α * x) = (α * α) * x := by ring
  rw [e] at h
  by_contra hx
  push_neg at hx
  have := mul_le_mul_of_nonneg_left hx h2.le
  rw [mul_zero] at this
  linarith

lemma neg_of_sq_mul {α x : ℝ} (hα : α ≠ 0) (h : α * (α * x) < 0) : x < 0 := by
  have h2 := sq_mul_pos_aux hα
  have e : α * (α * x) = (α * α) * x := by ring
  rw [e] at h
  by_contra hx
  push_neg at hx
  have := mul_nonneg h2.le hx
  linarith

lemma gap_of (w : World) (α : ℝ) (hα : α ≠ 0)
    (hB : w.P {ω | ¬ ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)} = 0)
    (k : ℕ)
    (hpos : 0 < w.P {ω | 0 < α * w.rhoL k ω ∧ α * w.rhoL (k + 1) ω < 0}) :
    ∃ n : ℕ, w.V k < n ∧ (n : ℝ) < w.V (k + 1) := by
  by_contra hno
  push_neg at hno
  have hsub : {ω | 0 < α * w.rhoL k ω ∧ α * w.rhoL (k + 1) ω < 0} ⊆
      {ω | ¬ ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)} := by
    intro ω hω
    show ¬ ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)
    intro hall
    have h1 : 0 < α * w.rhoL k ω := hω.1
    have h2 : α * w.rhoL (k + 1) ω < 0 := hω.2
    rw [hall k] at h1
    rw [hall (k + 1)] at h2
    have a1 := lt_of_frac_pos (w.hV k) (pos_of_sq_mul hα h1)
    have a2 := lt_of_frac_neg (w.hV (k + 1)) (neg_of_sq_mul hα h2)
    have hn : cnt k ω ≤ cnt (k + 1) ω := by
      rw [cnt_succ]
      omega
    have hmono : (cnt k ω : ℝ) ≤ (cnt (k + 1) ω : ℝ) := by exact_mod_cast hn
    have := hno (cnt k ω) a1
    linarith
  have := lt_of_lt_of_le hpos (le_of_le_of_eq (measure_mono hsub) hB)
  exact lt_irrefl _ this

lemma m_mono (V : ℕ → ℝ) (m : ℕ → ℕ) (hm : ∀ k, V k < m k ∧ (m k : ℝ) < V (k + 1))
    (j : ℕ) : m j ≤ m (j + 1) := by
  have h1 := (hm j).2
  have h2 := (hm (j + 1)).1
  have h : (m j : ℝ) < (m (j + 1) : ℝ) := lt_trans h1 h2
  exact_mod_cast h.le

lemma prev_le (V : ℕ → ℝ) (m : ℕ → ℕ) (hm : ∀ k, V k < m k ∧ (m k : ℝ) < V (k + 1))
    (j : ℕ) : prevM m j ≤ m j := by
  cases j with
  | zero =>
    rw [prevM_zero]
    exact Nat.zero_le _
  | succ j =>
    rw [prevM_succ]
    exact m_mono V m hm j

lemma prev_lt (V : ℕ → ℝ) (hV0 : 0 < V 0) (m : ℕ → ℕ)
    (hm : ∀ k, V k < m k ∧ (m k : ℝ) < V (k + 1)) (j : ℕ) :
    ((prevM m j : ℕ) : ℝ) < V j := by
  cases j with
  | zero =>
    rw [prevM_zero, Nat.cast_zero]
    exact hV0
  | succ j =>
    rw [prevM_succ]
    exact (hm j).2

lemma tgt_mono (V : ℕ → ℝ) (m : ℕ → ℕ) (hm : ∀ k, V k < m k ∧ (m k : ℝ) < V (k + 1))
    (τ : ℕ → Bool) (j : ℕ) : tgt m τ j ≤ tgt m τ (j + 1) := by
  have h1 : tgt m τ j ≤ m j := by
    unfold tgt
    split_ifs
    · exact le_rfl
    · exact prev_le V m hm j
  have h2 : m j ≤ tgt m τ (j + 1) := by
    unfold tgt
    split_ifs
    · exact m_mono V m hm j
    · rw [prevM_succ]
  exact le_trans h1 h2

lemma tgt_gt (V : ℕ → ℝ) (m : ℕ → ℕ) (hm : ∀ k, V k < m k ∧ (m k : ℝ) < V (k + 1))
    (τ : ℕ → Bool) (j : ℕ) (h : τ j = true) : V j < ((tgt m τ j : ℕ) : ℝ) := by
  unfold tgt
  rw [if_pos h]
  exact (hm j).1

lemma tgt_lt (V : ℕ → ℝ) (hV0 : 0 < V 0) (m : ℕ → ℕ)
    (hm : ∀ k, V k < m k ∧ (m k : ℝ) < V (k + 1))
    (τ : ℕ → Bool) (j : ℕ) (h : τ j = false) : ((tgt m τ j : ℕ) : ℝ) < V j := by
  unfold tgt
  rw [if_neg (by first | simp [h] | (rw [h]; decide))]
  exact prev_lt V hV0 m hm j

lemma shl_sum (N : ℕ → ℕ) (h : ∀ j, N j ≤ N (j + 1)) :
    ∀ k, ∑ i ∈ Finset.range (k + 1), shl N i = N k := by
  intro k
  induction k with
  | zero => first | (rw [Finset.sum_range_one]; rfl) | simp [shl]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    show N k + (N (k + 1) - N k) = N (k + 1)
    have := h k
    omega

lemma sign_ok (α x : ℝ) (hα : α ≠ 0) (b : Bool)
    (hx : fl α b = true → 0 < x) (hx' : fl α b = false → x < 0) :
    (b = true → 0 < α * x) ∧ (b = false → α * x < 0) := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have e : fl α b = !b := by
      unfold fl
      exact if_neg (not_lt.2 hneg.le)
    rw [e] at hx hx'
    cases b
    · refine ⟨fun h => ?_, fun _ => mul_neg_of_neg_of_pos hneg (hx rfl)⟩
      exact absurd h (by decide)
    · refine ⟨fun _ => mul_pos_of_neg_of_neg hneg (hx' rfl), fun h => ?_⟩
      exact absurd h (by decide)
  · have e : fl α b = b := by
      unfold fl
      exact if_pos hpos
    rw [e] at hx hx'
    cases b
    · refine ⟨fun h => ?_, fun _ => mul_neg_of_pos_of_neg hpos (hx' rfl)⟩
      exact absurd h (by decide)
    · refine ⟨fun _ => mul_pos hpos (hx rfl), fun h => ?_⟩
      exact absurd h (by decide)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  unfold Result
  intro k σ
  obtain ⟨α, hα, hform, _, hsign⟩ := hH
  have hB : w.P {ω | ¬ ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)} = 0 :=
    ae_iff.1 (ae_all_iff.2 hform)
  have hpos : ∀ j, 0 < w.P {ω | 0 < α * w.rhoL j ω ∧ α * w.rhoL (j + 1) ω < 0} := by
    intro j
    rcases lt_or_gt_of_ne hα with hneg | hpo
    · refine lt_of_lt_of_le (hsign j).2 (measure_mono ?_)
      intro ω hω
      exact show 0 < α * w.rhoL j ω ∧ α * w.rhoL (j + 1) ω < 0 from
        ⟨mul_pos_of_neg_of_neg hneg hω.1, mul_neg_of_neg_of_pos hneg hω.2⟩
    · refine lt_of_lt_of_le (hsign j).1 (measure_mono ?_)
      intro ω hω
      exact show 0 < α * w.rhoL j ω ∧ α * w.rhoL (j + 1) ω < 0 from
        ⟨mul_pos hpo hω.1, mul_neg_of_pos_of_neg hpo hω.2⟩
  have hgap : ∀ j, ∃ n : ℕ, w.V j < n ∧ (n : ℝ) < w.V (j + 1) :=
    fun j => gap_of w α hα hB j (hpos j)
  choose m hm using hgap
  have hmono : ∀ j, tgt m (tau α σ) j ≤ tgt m (tau α σ) (j + 1) :=
    tgt_mono w.V m hm (tau α σ)
  have hcyl : 0 < w.P {ω | ∀ i ∈ Finset.range (k + 1), ω i = shl (tgt m (tau α σ)) i} := by
    rw [w.law k (shl (tgt m (tau α σ)))]
    exact ENNReal.ofReal_pos.2 (Finset.prod_pos (fun i _ => poisL_pos (dV_pos w i) _))
  have hsub : {ω | ∀ i ∈ Finset.range (k + 1), ω i = shl (tgt m (tau α σ)) i} ⊆
      {ω | ∀ j ≤ k, (σ j = true → 0 < w.rhoL j ω) ∧ (σ j = false → w.rhoL j ω < 0)} ∪
      {ω | ¬ ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)} := by
    intro ω hω
    have hω' : ∀ i ∈ Finset.range (k + 1), ω i = shl (tgt m (tau α σ)) i := hω
    by_cases hall : ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)
    · apply Set.mem_union_left
      show ∀ j ≤ k, (σ j = true → 0 < w.rhoL j ω) ∧ (σ j = false → w.rhoL j ω < 0)
      intro j hj
      have hc : cnt j ω = tgt m (tau α σ) j := by
        unfold cnt
        rw [← shl_sum _ hmono j]
        exact Finset.sum_congr rfl (fun i hi => hω' i (Finset.mem_range.2
          (by have := Finset.mem_range.1 hi; omega)))
      have hs := sign_ok α ((((tgt m (tau α σ) j : ℕ) : ℝ) - w.V j) / w.V j) hα (σ j)
        (fun h => frac_pos_of_lt (w.hV j) (tgt_gt w.V m hm (tau α σ) j h))
        (fun h => frac_neg_of_lt (w.hV j) (tgt_lt w.V (w.hV 0) m hm (tau α σ) j h))
      rw [hall j, hc]
      exact hs
    · exact Set.mem_union_right _ hall
  have hU : w.P ({ω | ∀ j ≤ k, (σ j = true → 0 < w.rhoL j ω) ∧ (σ j = false → w.rhoL j ω < 0)} ∪
      {ω | ¬ ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)}) ≤
      w.P {ω | ∀ j ≤ k, (σ j = true → 0 < w.rhoL j ω) ∧ (σ j = false → w.rhoL j ω < 0)} +
      w.P {ω | ¬ ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)} :=
    measure_union_le _ _
  have hM : w.P {ω | ∀ i ∈ Finset.range (k + 1), ω i = shl (tgt m (tau α σ)) i} ≤
      w.P ({ω | ∀ j ≤ k, (σ j = true → 0 < w.rhoL j ω) ∧ (σ j = false → w.rhoL j ω < 0)} ∪
      {ω | ¬ ∀ j, w.rhoL j ω = α * (((cnt j ω : ℝ) - w.V j) / w.V j)}) :=
    measure_mono hsub
  have h3 := le_trans hM hU
  rw [hB, add_zero] at h3
  exact lt_of_lt_of_le hcyl h3

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨W0, fun h => ?_⟩
  unfold Result at h
  have h0 := h 0 (fun _ => true)
  refine absurd h0 (not_lt.2 (le_of_eq (measure_mono_null ?_ measure_empty)))
  intro ω hω
  have h1 : 0 < W0.rhoL 0 ω := (hω 0 le_rfl).1 rfl
  have h2 : W0.rhoL 0 ω = 0 := rfl
  rw [h2] at h1
  exact absurd h1 (lt_irrefl 0)
