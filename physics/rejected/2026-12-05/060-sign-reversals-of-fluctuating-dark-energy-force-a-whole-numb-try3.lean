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
/-- Between consecutive epochs the causal-past 4-volume (Planck units) passes a whole number,
and at epoch `k` the causal past exceeds `k` Planck 4-volumes. -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, w.V k < (n : ℝ) ∧ (n : ℝ) < w.V (k + 1)) ∧
  ∀ k : ℕ, (k : ℝ) < w.V k

-- @@ Proof
open MeasureTheory

lemma exists_good_of_pos {μ : Measure (ℕ → ℕ)} {S : Set (ℕ → ℕ)} {p : (ℕ → ℕ) → Prop}
    (hS : 0 < μ S) (hp : ∀ᵐ ω ∂μ, p ω) : ∃ ω ∈ S, p ω := by
  by_contra hcon
  push_neg at hcon
  have hsub : S ⊆ {ω | ¬ p ω} := fun ω hω => hcon ω hω
  have h0 : μ {ω | ¬ p ω} = 0 := ae_iff.mp hp
  have hz : μ S = 0 := measure_mono_null hsub h0
  rw [hz] at hS
  exact lt_irrefl _ hS

lemma sign_core {α q0 q1 : ℝ}
    (hs : (0 < α ∧ 0 < α * q0 ∧ α * q1 < 0) ∨ (α < 0 ∧ α * q0 < 0 ∧ 0 < α * q1)) :
    0 < q0 ∧ q1 < 0 := by
  rcases hs with ⟨ha, h0, h1⟩ | ⟨ha, h0, h1⟩
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

lemma sub_eq_q (x v : ℝ) (hv : 0 < v) : x - v = ((x - v) / v) * v := by
  have hv' : v ≠ 0 := ne_of_gt hv
  first
    | exact (div_mul_cancel₀ (x - v) hv').symm
    | (rw [div_mul_cancel₀ _ hv'])
    | (rw [div_mul_eq_mul_div, mul_div_assoc, div_self hv', mul_one])
    | (field_simp; done)
    | (field_simp; ring)

lemma gap_of_hyp (w : World) (h : Hypothesis w) (k : ℕ) :
    ∃ n : ℕ, w.V k < (n : ℝ) ∧ (n : ℝ) < w.V (k + 1) := by
  unfold Hypothesis at h
  obtain ⟨α, hα, h1, _, h3⟩ := h
  have hae : ∀ᵐ ω ∂w.P, w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k) ∧
      w.rhoL (k + 1) ω = α * (((cnt (k + 1) ω : ℝ) - w.V (k + 1)) / w.V (k + 1)) :=
    (h1 k).and (h1 (k + 1))
  have hex : ∃ ω, ((0 < α ∧ 0 < w.rhoL k ω ∧ w.rhoL (k + 1) ω < 0) ∨
      (α < 0 ∧ w.rhoL k ω < 0 ∧ 0 < w.rhoL (k + 1) ω)) ∧
      (w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k) ∧
      w.rhoL (k + 1) ω = α * (((cnt (k + 1) ω : ℝ) - w.V (k + 1)) / w.V (k + 1))) := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · obtain ⟨ω, hωS, hωe⟩ := exists_good_of_pos (h3 k).2 hae
      exact ⟨ω, Or.inr ⟨hneg, hωS.1, hωS.2⟩, hωe⟩
    · obtain ⟨ω, hωS, hωe⟩ := exists_good_of_pos (h3 k).1 hae
      exact ⟨ω, Or.inl ⟨hpos, hωS.1, hωS.2⟩, hωe⟩
  obtain ⟨ω, hs, e0, e1⟩ := hex
  rw [e0, e1] at hs
  have hq := sign_core hs
  have hV0 := w.hV k
  have hV1 := w.hV (k + 1)
  have d0 := sub_eq_q (cnt k ω : ℝ) (w.V k) hV0
  have d1 := sub_eq_q (cnt (k + 1) ω : ℝ) (w.V (k + 1)) hV1
  have p0 : 0 < (cnt k ω : ℝ) - w.V k := by
    rw [d0]
    exact mul_pos hq.1 hV0
  have p1 : (cnt (k + 1) ω : ℝ) - w.V (k + 1) < 0 := by
    rw [d1]
    exact mul_neg_of_neg_of_pos hq.2 hV1
  have hmN : cnt k ω ≤ cnt (k + 1) ω := by
    rw [cnt_succ]
    exact Nat.le_add_right _ _
  have hm : (cnt k ω : ℝ) ≤ (cnt (k + 1) ω : ℝ) := by exact_mod_cast hmN
  exact ⟨cnt k ω, by linarith, by linarith⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have gap := gap_of_hyp w h
  have climb : ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ n ∧ (n : ℝ) < w.V (k + 1) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨n, hn1, hn2⟩ := gap 0
      have hpos : (0 : ℝ) < n := lt_trans (w.hV 0) hn1
      have hposN : 0 < n := by exact_mod_cast hpos
      exact ⟨n, by omega, hn2⟩
    | succ j ih =>
      obtain ⟨m, hm1, hm2⟩ := ih
      obtain ⟨n, hn1, hn2⟩ := gap (j + 1)
      have hmn : (m : ℝ) < n := lt_trans hm2 hn1
      have hmnN : m < n := by exact_mod_cast hmn
      exact ⟨n, by omega, hn2⟩
  refine ⟨gap, fun k => ?_⟩
  cases k with
  | zero =>
    simpa using w.hV 0
  | succ j =>
    obtain ⟨n, hn1, hn2⟩ := climb j
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact lt_of_le_of_lt h1 hn2

def Vn : ℕ → ℝ
  | 0 => 511 / 2
  | k + 1 => V0 (k + 1)

lemma V0_one : V0 1 = 256 := by
  unfold V0 tPl
  norm_num

lemma Vn_pos (k : ℕ) : 0 < Vn k := by
  cases k with
  | zero =>
    have e : Vn 0 = 511 / 2 := by first | rfl | simp [Vn]
    rw [e]
    norm_num
  | succ j =>
    have e : Vn (j + 1) = V0 (j + 1) := by first | rfl | simp [Vn]
    rw [e]
    exact V0_pos (j + 1)

lemma Vn_lt (k : ℕ) : Vn k < Vn (k + 1) := by
  cases k with
  | zero =>
    show Vn 0 < Vn 1
    have e0 : Vn 0 = 511 / 2 := by first | rfl | simp [Vn]
    have e1 : Vn 1 = V0 1 := by first | rfl | simp [Vn]
    rw [e0, e1, V0_one]
    norm_num
  | succ j =>
    show Vn (j + 1) < Vn (j + 1 + 1)
    have e0 : Vn (j + 1) = V0 (j + 1) := by first | rfl | simp [Vn]
    have e1 : Vn (j + 1 + 1) = V0 (j + 1 + 1) := by first | rfl | simp [Vn]
    rw [e0, e1]
    exact V0_lt (j + 1)

lemma dVn_pos : ∀ i, 0 < dV Vn i
  | 0 => by
    have e : dV Vn 0 = Vn 0 := by first | rfl | simp [dV]
    rw [e]
    exact Vn_pos 0
  | i + 1 => by
    have e : dV Vn (i + 1) = Vn (i + 1) - Vn i := by first | rfl | simp [dV]
    rw [e]
    linarith [Vn_lt i]

def Pn : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun i => (poisPMF (dV Vn i) (dVn_pos i).le).toMeasure)

lemma Pn_cyl (k : ℕ) (s : ℕ → ℕ) :
    Pn {ω | ∀ i ∈ Finset.range (k + 1), ω i = s i}
      = ENNReal.ofReal (∏ i ∈ Finset.range (k + 1), poisL (dV Vn i) (s i)) := by
  have hset : {ω : ℕ → ℕ | ∀ i ∈ Finset.range (k + 1), ω i = s i}
      = Set.pi (↑(Finset.range (k + 1)) : Set ℕ) (fun i => ({s i} : Set ℕ)) := by
    ext ω
    first
      | simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
      | simp [Set.mem_pi]
  rw [hset, ENNReal.ofReal_prod_of_nonneg (fun i _ => poisL_nonneg (dVn_pos i).le (s i))]
  unfold Pn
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

lemma scalingn : ∃ a A : ℝ, 0 < a ∧ ∀ k,
    a ≤ rhoM0 k * tPl k ^ 2 ∧ rhoM0 k * tPl k ^ 2 ≤ A ∧
      a ≤ Vn k / tPl k ^ 4 ∧ Vn k / tPl k ^ 4 ≤ A := by
  refine ⟨1, 16, one_pos, fun k => ?_⟩
  have h1 : rhoM0 k * tPl k ^ 2 = 1 := by
    unfold rhoM0
    exact one_div_mul_cancel (pow_ne_zero 2 (tPl_pos k).ne')
  rw [h1]
  cases k with
  | zero =>
    have h2 : Vn 0 / tPl 0 ^ 4 = 511 / 32 := by
      have e : Vn 0 = 511 / 2 := by first | rfl | simp [Vn]
      rw [e]
      unfold tPl
      norm_num
    rw [h2]
    norm_num
  | succ j =>
    have h2 : Vn (j + 1) / tPl (j + 1) ^ 4 = 1 := by
      have e : Vn (j + 1) = V0 (j + 1) := by first | rfl | simp [Vn]
      rw [e]
      unfold V0
      exact div_self (pow_pos (tPl_pos (j + 1)) 4).ne'
    rw [h2]
    norm_num

def Wn : World where
  t := tPl
  ht := tPl_pos
  htgrow := tPl_lt
  htunb := tPl_unb
  rhoM := rhoM0
  hrhoM := rhoM0_pos
  V := Vn
  hV := Vn_pos
  hVgrow := Vn_lt
  scaling := scalingn
  P := Pn
  law := Pn_cyl
  rhoL := fun _ _ => 0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨Wn, ?_⟩
  rintro ⟨hgap, _⟩
  obtain ⟨n, h1, h2⟩ := hgap 0
  have e0 : Wn.V 0 = 511 / 2 := by first | rfl | simp [Wn, Vn]
  have e1 : Wn.V (0 + 1) = 256 := by
    have e : Wn.V (0 + 1) = V0 1 := by first | rfl | simp [Wn, Vn]
    rw [e, V0_one]
  have h1' : (511 / 2 : ℝ) < n := lt_of_eq_of_lt e0.symm h1
  have h2' : (n : ℝ) < 256 := lt_of_lt_of_eq h2 e1
  have h1'' : (255 : ℝ) < n := by linarith
  have a : 255 < n := by exact_mod_cast h1''
  have b : n < 256 := by exact_mod_cast h2'
  omega
