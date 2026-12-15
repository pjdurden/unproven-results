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

/-- In the history `ω`, the ratio of dark energy to ambient density is unbounded in both
directions at late times: for every factor `M` and every epoch `K`, some epoch after `K` has
dark energy above `M` times the ambient density, and some epoch after `K` has dark energy
below `-M` times the ambient density. -/
def SwingsForever (w : World) (ω : ℕ → ℕ) : Prop :=
  ∀ (M : ℝ) (K : ℕ),
    (∃ k, K ≤ k ∧ M * w.rhoM k < w.rhoL k ω) ∧
    (∃ k, K ≤ k ∧ w.rhoL k ω < -(M * w.rhoM k))

/-- Almost every history swings forever. -/
def Result (w : World) : Prop := ∀ᵐ ω ∂w.P, SwingsForever w ω

-- @@ Proof
open MeasureTheory

/-! ### Cylinders: histories with a prescribed finite past -/

def cyl (K : ℕ) (s : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {ω | ∀ i ∈ Finset.range (K + 1), ω i = s i}

def upd (s : ℕ → ℕ) (K n : ℕ) : ℕ → ℕ := fun i => if i = K + 1 then n else s i

lemma upd_self (s : ℕ → ℕ) (K n : ℕ) : upd s K n (K + 1) = n := by
  unfold upd
  exact if_pos rfl

lemma upd_lt (s : ℕ → ℕ) (K n : ℕ) {i : ℕ} (hi : i < K + 1) : upd s K n i = s i := by
  unfold upd
  exact if_neg (by omega)

lemma dVw_pos (w : World) (i : ℕ) : 0 < dV w.V i := by
  cases i with
  | zero =>
    have e : dV w.V 0 = w.V 0 := by first | rfl | simp [dV]
    rw [e]
    exact w.hV 0
  | succ i =>
    have e : dV w.V (i + 1) = w.V (i + 1) - w.V i := by first | rfl | simp [dV]
    rw [e]
    exact sub_pos.mpr (w.hVgrow i)

lemma dVw_succ (w : World) (i : ℕ) : dV w.V (i + 1) = w.V (i + 1) - w.V i := by
  first | rfl | simp [dV]

lemma cyl_meas (K : ℕ) (s : ℕ → ℕ) : MeasurableSet (cyl K s) := by
  have h : cyl K s = ⋂ i ∈ Finset.range (K + 1), (fun ω : ℕ → ℕ => ω i) ⁻¹' {s i} := by
    ext ω
    first
      | simp only [cyl, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
      | simp [cyl]
  rw [h]
  exact Finset.measurableSet_biInter _
    (fun i _ => measurable_pi_apply i (measurableSet_singleton _))

lemma cnt_meas (k : ℕ) : Measurable (fun ω : ℕ → ℕ => cnt k ω) := by
  induction k with
  | zero =>
    have h : (fun ω : ℕ → ℕ => cnt 0 ω) = fun ω => ω 0 := by
      funext ω
      simp [cnt]
    rw [h]
    exact measurable_pi_apply 0
  | succ k ih =>
    have h : (fun ω : ℕ → ℕ => cnt (k + 1) ω) = fun ω => cnt k ω + ω (k + 1) := by
      funext ω
      exact cnt_succ k ω
    rw [h]
    exact ih.add (measurable_pi_apply (k + 1))

lemma cnt_cyl {K : ℕ} {s ω : ℕ → ℕ} (h : ω ∈ cyl K s) : cnt K ω = cnt K s := by
  have h' : ∀ i ∈ Finset.range (K + 1), ω i = s i := h
  unfold cnt
  exact Finset.sum_congr rfl h'

lemma cnt_upd (s : ℕ → ℕ) (K n : ℕ) : cnt (K + 1) (upd s K n) = cnt K s + n := by
  have h : cnt K (upd s K n) = cnt K s := by
    unfold cnt
    exact Finset.sum_congr rfl (fun i hi => upd_lt s K n (Finset.mem_range.mp hi))
  rw [cnt_succ, upd_self, h]

lemma cnt_le (K d : ℕ) (ω : ℕ → ℕ) : ∃ N, cnt (K + d) ω = cnt K ω + N := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨N + ω (K + d + 1), ?_⟩
    have e : cnt (K + (d + 1)) ω = cnt (K + d) ω + ω (K + d + 1) := cnt_succ (K + d) ω
    rw [e, h, add_assoc]

lemma cyl_upd (w : World) (K n : ℕ) (s : ℕ → ℕ) :
    w.P (cyl (K + 1) (upd s K n))
      = w.P (cyl K s) * ENNReal.ofReal (poisL (dV w.V (K + 1)) n) := by
  have h1 : w.P (cyl (K + 1) (upd s K n)) = ENNReal.ofReal
      (∏ i ∈ Finset.range (K + 1 + 1), poisL (dV w.V i) (upd s K n i)) :=
    w.law (K + 1) (upd s K n)
  have h2 : w.P (cyl K s) = ENNReal.ofReal
      (∏ i ∈ Finset.range (K + 1), poisL (dV w.V i) (s i)) := w.law K s
  have h4 : ∏ i ∈ Finset.range (K + 1), poisL (dV w.V i) (upd s K n i)
      = ∏ i ∈ Finset.range (K + 1), poisL (dV w.V i) (s i) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [upd_lt s K n (Finset.mem_range.mp hi)]
  have h3 : ∏ i ∈ Finset.range (K + 1 + 1), poisL (dV w.V i) (upd s K n i)
      = (∏ i ∈ Finset.range (K + 1), poisL (dV w.V i) (s i))
        * poisL (dV w.V (K + 1)) n := by
    rw [Finset.prod_range_succ, upd_self, h4]
  have h0 : 0 ≤ ∏ i ∈ Finset.range (K + 1), poisL (dV w.V i) (s i) :=
    Finset.prod_nonneg (fun i _ => poisL_nonneg (dVw_pos w i).le _)
  rw [h1, h2, h3, ENNReal.ofReal_mul h0]

lemma cyl_iUnion (K : ℕ) (s : ℕ → ℕ) : cyl K s = ⋃ n, cyl (K + 1) (upd s K n) := by
  ext ω
  constructor
  · intro h
    have h' : ∀ i ∈ Finset.range (K + 1), ω i = s i := h
    refine Set.mem_iUnion.mpr ⟨ω (K + 1), ?_⟩
    show ∀ i ∈ Finset.range (K + 1 + 1), ω i = upd s K (ω (K + 1)) i
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases e : i = K + 1
    · rw [e, upd_self]
    · have hlt : i < K + 1 := by omega
      rw [upd_lt s K _ hlt]
      exact h' i (Finset.mem_range.mpr hlt)
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    have hn' : ∀ i ∈ Finset.range (K + 1 + 1), ω i = upd s K n i := hn
    show ∀ i ∈ Finset.range (K + 1), ω i = s i
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hn' i (Finset.mem_range.mpr (by omega)), upd_lt s K n hi']

lemma cyl_disj (K : ℕ) (s : ℕ → ℕ) :
    Pairwise (Function.onFun Disjoint (fun n => cyl (K + 1) (upd s K n))) := by
  intro m n hmn
  show Disjoint (cyl (K + 1) (upd s K m)) (cyl (K + 1) (upd s K n))
  refine Set.disjoint_left.mpr (fun ω hm hn => hmn ?_)
  have hm' : ∀ i ∈ Finset.range (K + 1 + 1), ω i = upd s K m i := hm
  have hn' : ∀ i ∈ Finset.range (K + 1 + 1), ω i = upd s K n i := hn
  have a := hm' (K + 1) (Finset.mem_range.mpr (by omega))
  have b := hn' (K + 1) (Finset.mem_range.mpr (by omega))
  rw [upd_self] at a
  rw [upd_self] at b
  exact a.symm.trans b

/-! ### Generating function of the counts, given a finite past -/

lemma pois_pgf (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    ∑' n, ENNReal.ofReal (poisL r n * z ^ n)
      = ENNReal.ofReal (Real.exp (r * (z - 1))) := by
  have hs := (poisL_hasSum (r * z) (mul_nonneg hr hz)).mul_left (Real.exp (r * (z - 1)))
  rw [mul_one] at hs
  have he : ∀ n, poisL r n * z ^ n = Real.exp (r * (z - 1)) * poisL (r * z) n := by
    intro n
    unfold poisL
    have h : Real.exp (-r) = Real.exp (r * (z - 1)) * Real.exp (-(r * z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h, mul_pow]
    ring
  calc ∑' n, ENNReal.ofReal (poisL r n * z ^ n)
      = ∑' n, ENNReal.ofReal (Real.exp (r * (z - 1)) * poisL (r * z) n) :=
        tsum_congr (fun n => by rw [he n])
    _ = ENNReal.ofReal (∑' n, Real.exp (r * (z - 1)) * poisL (r * z) n) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun n => mul_nonneg (Real.exp_pos _).le (poisL_nonneg (mul_nonneg hr hz) n))
          hs.summable).symm
    _ = ENNReal.ofReal (Real.exp (r * (z - 1))) := by rw [hs.tsum_eq]

lemma pgf (w : World) (z : ℝ) (hz : 0 ≤ z) : ∀ (d K : ℕ) (s : ℕ → ℕ),
    ∫⁻ ω in cyl K s, ENNReal.ofReal (z ^ cnt (K + d) ω) ∂w.P
      = w.P (cyl K s) * ENNReal.ofReal
          (z ^ cnt K s * Real.exp ((w.V (K + d) - w.V K) * (z - 1))) := by
  intro d
  induction d with
  | zero =>
    intro K s
    have hc : ∀ ω ∈ cyl K s, ENNReal.ofReal (z ^ cnt (K + 0) ω)
        = ENNReal.ofReal (z ^ cnt K s) := by
      intro ω hω
      have e : cnt (K + 0) ω = cnt K s := cnt_cyl hω
      rw [e]
    have h1 : ∫⁻ ω in cyl K s, ENNReal.ofReal (z ^ cnt (K + 0) ω) ∂w.P
        = ∫⁻ _ω in cyl K s, ENNReal.ofReal (z ^ cnt K s) ∂w.P := by
      first
        | exact setLIntegral_congr_fun (cyl_meas K s) (fun ω hω => hc ω hω)
        | exact setLIntegral_congr_fun (cyl_meas K s) (ae_of_all _ (fun ω hω => hc ω hω))
    have h2 : ∫⁻ _ω in cyl K s, ENNReal.ofReal (z ^ cnt K s) ∂w.P
        = ENNReal.ofReal (z ^ cnt K s) * w.P (cyl K s) := by
      first
        | exact setLIntegral_const _ _
        | simp
    have e : z ^ cnt K s * Real.exp ((w.V (K + 0) - w.V K) * (z - 1)) = z ^ cnt K s := by
      simp
    rw [h1, h2, e, mul_comm]
  | succ d ih =>
    intro K s
    have e : K + (d + 1) = K + 1 + d := by omega
    rw [e]
    have h1 : ∫⁻ ω in cyl K s, ENNReal.ofReal (z ^ cnt (K + 1 + d) ω) ∂w.P
        = ∑' n, ∫⁻ ω in cyl (K + 1) (upd s K n),
            ENNReal.ofReal (z ^ cnt (K + 1 + d) ω) ∂w.P := by
      conv_lhs => rw [cyl_iUnion K s]
      exact lintegral_iUnion (fun n => cyl_meas _ _) (cyl_disj K s) _
    have hy : 0 ≤ z ^ cnt K s * Real.exp ((w.V (K + 1 + d) - w.V (K + 1)) * (z - 1)) :=
      mul_nonneg (pow_nonneg hz _) (Real.exp_pos _).le
    have h2 : ∀ n, ∫⁻ ω in cyl (K + 1) (upd s K n),
          ENNReal.ofReal (z ^ cnt (K + 1 + d) ω) ∂w.P
        = w.P (cyl K s) * ENNReal.ofReal
            (z ^ cnt K s * Real.exp ((w.V (K + 1 + d) - w.V (K + 1)) * (z - 1)))
          * ENNReal.ofReal (poisL (dV w.V (K + 1)) n * z ^ n) := by
      intro n
      rw [ih (K + 1) (upd s K n), cyl_upd, cnt_upd]
      have hp : 0 ≤ poisL (dV w.V (K + 1)) n := poisL_nonneg (dVw_pos w (K + 1)).le n
      have r1 : ENNReal.ofReal (poisL (dV w.V (K + 1)) n) * ENNReal.ofReal
            (z ^ (cnt K s + n) * Real.exp ((w.V (K + 1 + d) - w.V (K + 1)) * (z - 1)))
          = ENNReal.ofReal
            (z ^ cnt K s * Real.exp ((w.V (K + 1 + d) - w.V (K + 1)) * (z - 1)))
            * ENNReal.ofReal (poisL (dV w.V (K + 1)) n * z ^ n) := by
        rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hy]
        congr 1
        ring
      exact (mul_assoc _ _ _).trans
        ((congrArg (fun x => w.P (cyl K s) * x) r1).trans (mul_assoc _ _ _).symm)
    rw [h1, tsum_congr h2, ENNReal.tsum_mul_left,
      pois_pgf _ z (dVw_pos w (K + 1)).le hz]
    have hexp : (w.V (K + 1 + d) - w.V (K + 1)) * (z - 1) + dV w.V (K + 1) * (z - 1)
        = (w.V (K + 1 + d) - w.V K) * (z - 1) := by
      rw [dVw_succ]
      ring
    have r2 : ENNReal.ofReal
            (z ^ cnt K s * Real.exp ((w.V (K + 1 + d) - w.V (K + 1)) * (z - 1)))
          * ENNReal.ofReal (Real.exp (dV w.V (K + 1) * (z - 1)))
        = ENNReal.ofReal
            (z ^ cnt K s * Real.exp ((w.V (K + 1 + d) - w.V K) * (z - 1))) := by
      rw [← ENNReal.ofReal_mul hy, ← hexp, Real.exp_add]
      congr 1
      ring
    exact (mul_assoc _ _ _).trans (congrArg (fun x => w.P (cyl K s) * x) r2)

/-! ### Second-moment lower bound, given a finite past -/

lemma cyl_ne_top (w : World) (K : ℕ) (s : ℕ → ℕ) : w.P (cyl K s) ≠ ⊤ := by
  have h : w.P (cyl K s) = ENNReal.ofReal
      (∏ i ∈ Finset.range (K + 1), poisL (dV w.V i) (s i)) := w.law K s
  rw [h]
  exact ENNReal.ofReal_ne_top

lemma pz (w : World) (z : ℝ) (hz : 0 < z) (K d : ℕ) (s : ℕ → ℕ)
    (E : Set (ℕ → ℕ)) (hE : MeasurableSet E)
    (hin : ∀ ω ∈ cyl K s,
      1 / 2 * (z ^ cnt K s * Real.exp ((w.V (K + d) - w.V K) * (z - 1)))
        < z ^ cnt (K + d) ω → ω ∈ E) :
    w.P (cyl K s) ≤
      ENNReal.ofReal (4 * Real.exp ((w.V (K + d) - w.V K) * (z - 1) ^ 2))
        * w.P (cyl K s ∩ E) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ,
      m = z ^ cnt K s * Real.exp ((w.V (K + d) - w.V K) * (z - 1)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = Real.exp ((w.V (K + d) - w.V K) * (z - 1) ^ 2) := ⟨_, rfl⟩
  have h1 := pgf w z hz.le d K s
  have h2 := pgf w (z ^ 2) (sq_nonneg z) d K s
  have hS : (z ^ 2) ^ cnt K s * Real.exp ((w.V (K + d) - w.V K) * (z ^ 2 - 1))
      = m ^ 2 * B := by
    have e : Real.exp ((w.V (K + d) - w.V K) * (z ^ 2 - 1))
        = Real.exp ((w.V (K + d) - w.V K) * (z - 1))
          * Real.exp ((w.V (K + d) - w.V K) * (z - 1))
          * Real.exp ((w.V (K + d) - w.V K) * (z - 1) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hm, hB, e]
    ring
  have hm0 : 0 < m := by
    rw [hm]
    exact mul_pos (pow_pos hz _) (Real.exp_pos _)
  have hB0 : 0 < B := by
    rw [hB]
    exact Real.exp_pos _
  rw [← hm] at h1
  rw [← hm] at hin
  rw [hS] at h2
  rw [← hB]
  have hX : 0 < m * B := mul_pos hm0 hB0
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ 4 * b * (m * B) = 1 := by
    have hX4 : 0 < 4 * (m * B) := by linarith
    refine ⟨(4 * (m * B))⁻¹, inv_pos.mpr hX4, ?_⟩
    calc 4 * (4 * (m * B))⁻¹ * (m * B) = (4 * (m * B))⁻¹ * (4 * (m * B)) := by
          rw [mul_comm (4 : ℝ) ((4 * (m * B))⁻¹), mul_assoc]
      _ = 1 := inv_mul_cancel₀ hX4.ne'
  have hm2 : 0 ≤ m / 2 := by linarith
  have hpt : ∀ ω ∈ cyl K s, ENNReal.ofReal (z ^ cnt (K + d) ω)
      ≤ ENNReal.ofReal (m / 2)
        + ENNReal.ofReal b * ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω)
        + E.indicator (fun _ => ENNReal.ofReal (m * B)) ω := by
    intro ω hC
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hz2 : 0 ≤ (z ^ 2) ^ cnt (K + d) ω := pow_nonneg (sq_nonneg z) _
      have hr : z ^ cnt (K + d) ω
          ≤ m / 2 + b * (z ^ 2) ^ cnt (K + d) ω + m * B := by
        have e : (z ^ 2) ^ cnt (K + d) ω = (z ^ cnt (K + d) ω) ^ 2 := by ring
        rw [e]
        have hid : b * (z ^ cnt (K + d) ω) ^ 2 - z ^ cnt (K + d) ω + m * B
            = b * (z ^ cnt (K + d) ω - 2 * (m * B)) ^ 2 := by
          linear_combination (z ^ cnt (K + d) ω - m * B) * hb
        have hnn : 0 ≤ b * (z ^ cnt (K + d) ω - 2 * (m * B)) ^ 2 :=
          mul_nonneg hb0.le (sq_nonneg _)
        rw [← hid] at hnn
        linarith
      calc ENNReal.ofReal (z ^ cnt (K + d) ω)
          ≤ ENNReal.ofReal (m / 2 + b * (z ^ 2) ^ cnt (K + d) ω + m * B) :=
            ENNReal.ofReal_le_ofReal hr
        _ = ENNReal.ofReal (m / 2)
            + ENNReal.ofReal b * ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω)
            + ENNReal.ofReal (m * B) := by
            rw [ENNReal.ofReal_add (add_nonneg hm2 (mul_nonneg hb0.le hz2)) hX.le,
              ENNReal.ofReal_add hm2 (mul_nonneg hb0.le hz2), ENNReal.ofReal_mul hb0.le]
    · have hle : z ^ cnt (K + d) ω ≤ 1 / 2 * m :=
        not_lt.mp (fun h => hω (hin ω hC h))
      have hle' : z ^ cnt (K + d) ω ≤ m / 2 := by linarith
      exact (ENNReal.ofReal_le_ofReal hle').trans (le_self_add.trans le_self_add)
  have hg : Measurable (fun n : ℕ => ENNReal.ofReal ((z ^ 2) ^ n)) := by
    first
      | exact measurable_from_nat
      | exact measurable_of_countable _
      | exact Measurable.of_discrete
  have hf : Measurable (fun ω : ℕ → ℕ => ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω)) :=
    hg.comp (cnt_meas (K + d))
  have hind : Measurable (E.indicator (fun _ : ℕ → ℕ => ENNReal.ofReal (m * B))) :=
    measurable_const.indicator hE
  have hint : ∫⁻ ω in cyl K s, ENNReal.ofReal (z ^ cnt (K + d) ω) ∂w.P
      ≤ ∫⁻ ω in cyl K s, (ENNReal.ofReal (m / 2)
        + ENNReal.ofReal b * ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω)
        + E.indicator (fun _ => ENNReal.ofReal (m * B)) ω) ∂w.P := by
    first
      | exact setLIntegral_mono' (cyl_meas K s) hpt
      | exact lintegral_mono_ae
          ((ae_restrict_iff' (cyl_meas K s)).mpr (ae_of_all _ hpt))
  have hsplit : ∫⁻ ω in cyl K s, (ENNReal.ofReal (m / 2)
        + ENNReal.ofReal b * ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω)
        + E.indicator (fun _ => ENNReal.ofReal (m * B)) ω) ∂w.P
      = (∫⁻ _ω in cyl K s, ENNReal.ofReal (m / 2) ∂w.P)
        + (∫⁻ ω in cyl K s,
            ENNReal.ofReal b * ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω) ∂w.P)
        + ∫⁻ ω in cyl K s, E.indicator (fun _ => ENNReal.ofReal (m * B)) ω ∂w.P := by
    have e1 := lintegral_add_right (μ := w.P.restrict (cyl K s))
      (fun ω : ℕ → ℕ => ENNReal.ofReal (m / 2)
        + ENNReal.ofReal b * ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω)) hind
    have e2 := lintegral_add_left (μ := w.P.restrict (cyl K s))
      (f := fun _ : ℕ → ℕ => ENNReal.ofReal (m / 2)) measurable_const
      (fun ω : ℕ → ℕ => ENNReal.ofReal b * ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω))
    exact e1.trans (congrArg (fun x => x
      + ∫⁻ ω in cyl K s, E.indicator (fun _ => ENNReal.ofReal (m * B)) ω ∂w.P) e2)
  have i1 : ∫⁻ _ω in cyl K s, ENNReal.ofReal (m / 2) ∂w.P
      = ENNReal.ofReal (m / 2) * w.P (cyl K s) := by
    first
      | exact setLIntegral_const _ _
      | simp
  have i2 : ∫⁻ ω in cyl K s,
        ENNReal.ofReal b * ENNReal.ofReal ((z ^ 2) ^ cnt (K + d) ω) ∂w.P
      = ENNReal.ofReal b * (w.P (cyl K s) * ENNReal.ofReal (m ^ 2 * B)) := by
    rw [lintegral_const_mul _ hf, h2]
  have i3 : ∫⁻ ω in cyl K s, E.indicator (fun _ => ENNReal.ofReal (m * B)) ω ∂w.P
      = ENNReal.ofReal (m * B) * w.P (cyl K s ∩ E) := by
    rw [lintegral_indicator_const hE, Measure.restrict_apply hE, Set.inter_comm]
  rw [hsplit, h1, i1, i2, i3] at hint
  have hpt1 : w.P (cyl K s) ≠ ⊤ := cyl_ne_top w K s
  have hqt : w.P (cyl K s ∩ E) ≠ ⊤ :=
    ne_top_of_le_ne_top hpt1 (measure_mono Set.inter_subset_left)
  obtain ⟨p, hp0, hpe⟩ : ∃ p : ℝ, 0 ≤ p ∧ w.P (cyl K s) = ENNReal.ofReal p :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hpt1).symm⟩
  obtain ⟨q, hq0, hqe⟩ : ∃ q : ℝ, 0 ≤ q ∧ w.P (cyl K s ∩ E) = ENNReal.ofReal q :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hqt).symm⟩
  have hS0 : 0 ≤ m ^ 2 * B := mul_nonneg (sq_nonneg m) hB0.le
  have t0 : w.P (cyl K s) * ENNReal.ofReal m = ENNReal.ofReal (p * m) := by
    rw [hpe, ENNReal.ofReal_mul hp0]
  have t1 : ENNReal.ofReal (m / 2) * w.P (cyl K s) = ENNReal.ofReal (m / 2 * p) := by
    rw [hpe, ENNReal.ofReal_mul hm2]
  have t2 : ENNReal.ofReal b * (w.P (cyl K s) * ENNReal.ofReal (m ^ 2 * B))
      = ENNReal.ofReal (b * (p * (m ^ 2 * B))) := by
    rw [hpe, ENNReal.ofReal_mul hb0.le, ENNReal.ofReal_mul hp0]
  have t3 : ENNReal.ofReal (m * B) * w.P (cyl K s ∩ E)
      = ENNReal.ofReal (m * B * q) := by
    rw [hqe, ENNReal.ofReal_mul hX.le]
  have n1 : 0 ≤ m / 2 * p := mul_nonneg hm2 hp0
  have n2 : 0 ≤ b * (p * (m ^ 2 * B)) := mul_nonneg hb0.le (mul_nonneg hp0 hS0)
  have n3 : 0 ≤ m * B * q := mul_nonneg hX.le hq0
  rw [t0, t1, t2, t3, ← ENNReal.ofReal_add n1 n2,
    ← ENNReal.ofReal_add (add_nonneg n1 n2) n3] at hint
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg n1 n2) n3)).mp hint
  have hbS : b * (p * (m ^ 2 * B)) = p * (m / 4) := by
    linear_combination (p * m / 4) * hb
  rw [hbS] at hreal
  have hfin : m * p ≤ m * (4 * B * q) := by nlinarith [hreal]
  have hpq : p ≤ 4 * B * q := le_of_mul_le_mul_left hfin hm0
  rw [hpe, hqe, ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 4 * B)]
  exact ENNReal.ofReal_le_ofReal hpq

/-! ### From the generating function to the size of the fluctuation -/

lemma one_add_le (u : ℝ) (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    1 + u ≤ Real.exp (u - u ^ 2 / 8) := by
  have h := Real.add_one_le_exp ((u - u ^ 2 / 8) / 2)
  have hu2 : u ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) (by linarith : (0 : ℝ) ≤ 1 + u)]
  have h0 : 0 ≤ (u - u ^ 2 / 8) / 2 + 1 := by linarith
  have e : Real.exp (u - u ^ 2 / 8)
      = Real.exp ((u - u ^ 2 / 8) / 2) * Real.exp ((u - u ^ 2 / 8) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_self_le_mul_self h0 h
  rw [e]
  refine le_trans ?_ h3
  have h5 : 0 ≤ (1 - u / 8) ^ 2 / 4 - 1 / 8 := by nlinarith [sq_nonneg u]
  have h4 : 0 ≤ u ^ 2 * ((1 - u / 8) ^ 2 / 4 - 1 / 8) := mul_nonneg (sq_nonneg u) h5
  nlinarith [h4]

lemma dev (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (R M v : ℝ) (N : ℕ) (hM : 0 ≤ M)
    (hvR : v * R = 9 * M + 8) (hv0 : 0 < v) (hv1 : v < 1)
    (h : 1 / 2 * Real.exp (R ^ 2 * (σ * v)) < (1 + σ * v) ^ N) :
    M * R < σ * ((N : ℝ) - R ^ 2) := by
  have hu1 : -1 ≤ σ * v := by
    rcases hσ with e | e <;> rw [e] <;> linarith
  have hu2 : σ * v ≤ 1 := by
    rcases hσ with e | e <;> rw [e] <;> linarith
  by_contra hcon0
  have hcon := not_lt.mp hcon0
  have hpow : (1 + σ * v) ^ N ≤ Real.exp ((N : ℝ) * (σ * v - (σ * v) ^ 2 / 8)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (one_add_le _ hu1 hu2) N
  have key : (N : ℝ) * (σ * v - (σ * v) ^ 2 / 8) - R ^ 2 * (σ * v)
      = (σ * ((N : ℝ) - R ^ 2)) * (v * (1 - σ * v / 8)) - (v * R) ^ 2 / 8 := by
    rcases hσ with e | e <;> rw [e] <;> ring
  have hb : (σ * ((N : ℝ) - R ^ 2)) * (v * (1 - σ * v / 8))
      ≤ (M * R) * (v * (1 - σ * v / 8)) :=
    mul_le_mul_of_nonneg_right hcon (mul_nonneg hv0.le (by linarith))
  have hb2 : (M * R) * (v * (1 - σ * v / 8)) ≤ M * (9 * M + 8) * (9 / 8) := by
    have e : (M * R) * (v * (1 - σ * v / 8)) = M * (9 * M + 8) * (1 - σ * v / 8) := by
      rw [← hvR]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM (by linarith))
  have hfin : (N : ℝ) * (σ * v - (σ * v) ^ 2 / 8) ≤ R ^ 2 * (σ * v) - 1 := by
    rw [hvR] at key
    have e : M * (9 * M + 8) * (9 / 8) - (9 * M + 8) ^ 2 / 8 = -(9 * M + 8) := by ring
    linarith
  have he : Real.exp (R ^ 2 * (σ * v) - 1) ≤ 1 / 2 * Real.exp (R ^ 2 * (σ * v)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Real.exp_pos (R ^ 2 * (σ * v))).le]
  have hlast := Real.exp_le_exp.mpr hfin
  linarith

/-! ### Every finite past leads to a large later fluctuation with a uniform chance -/

lemma V_unb (w : World) (T : ℝ) : ∃ k, T ≤ w.V k := by
  obtain ⟨a, A, ha, h⟩ := w.scaling
  obtain ⟨k, hk⟩ := w.htunb (max 1 (T / a))
  refine ⟨k, ?_⟩
  have h1 : 1 ≤ w.t k := le_trans (le_max_left _ _) hk
  have h2 : T / a ≤ w.t k := le_trans (le_max_right _ _) hk
  have h3 := (h k).2.2.1
  have ht4 : 0 < w.t k ^ 4 := pow_pos (w.ht k) 4
  have h4 : a * w.t k ^ 4 ≤ w.V k := (le_div_iff₀ ht4).mp h3
  have h5 : w.t k ≤ w.t k ^ 4 := by
    calc w.t k = w.t k ^ 1 := (pow_one _).symm
      _ ≤ w.t k ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have h6 : T ≤ w.t k * a := (div_le_iff₀ ha).mp h2
  have h7 := mul_le_mul_of_nonneg_left h5 ha.le
  linarith [mul_comm (w.t k) a]

/-- Histories whose atom count at epoch `k` deviates by more than `M √V` on the side `σ`. -/
def Exc (w : World) (σ M : ℝ) (k : ℕ) : Set (ℕ → ℕ) :=
  {ω | M * Real.sqrt (w.V k) < σ * ((cnt k ω : ℝ) - w.V k)}

lemma Exc_meas (w : World) (σ M : ℝ) (k : ℕ) : MeasurableSet (Exc w σ M k) := by
  have hS : MeasurableSet
      {n : ℕ | M * Real.sqrt (w.V k) < σ * ((n : ℝ) - w.V k)} := by
    first
      | exact MeasurableSet.of_discrete
      | exact (Set.to_countable _).measurableSet
      | trivial
  exact (cnt_meas k) hS

lemma Exc_dep (w : World) (σ M : ℝ) (k : ℕ) (ω ω' : ℕ → ℕ)
    (h : ∀ i ∈ Finset.range (k + 1), ω i = ω' i) (hω : ω ∈ Exc w σ M k) :
    ω' ∈ Exc w σ M k := by
  have e : cnt k ω = cnt k ω' := cnt_cyl (K := k) (s := ω') (ω := ω) h
  have h' : M * Real.sqrt (w.V k) < σ * ((cnt k ω : ℝ) - w.V k) := hω
  rw [e] at h'
  exact h'

lemma step (w : World) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (M : ℝ) (hM : 0 ≤ M)
    (K : ℕ) (s : ℕ → ℕ) :
    ∃ d, w.P (cyl K s) ≤ ENNReal.ofReal (4 * Real.exp ((9 * (2 * M + 2) + 8) ^ 2))
      * w.P (cyl K s ∩ Exc w σ M (K + d)) := by
  obtain ⟨d, hd⟩ := V_unb w
    (2 * w.V K + (9 * (2 * M + 2) + 8) ^ 2 + 1 + ((cnt K s : ℝ) - w.V K) ^ 2)
  refine ⟨d, ?_⟩
  have hmono : w.V d ≤ w.V (K + d) :=
    (strictMono_nat_of_lt_succ w.hVgrow).monotone (by omega)
  have hVK := w.hV K
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 9 * (2 * M + 2) + 8 := ⟨_, rfl⟩
  rw [← hL] at hd
  rw [← hL]
  have hL0 : 0 < L := by rw [hL]; linarith
  have hsq1 := sq_nonneg ((cnt K s : ℝ) - w.V K)
  have hsq2 := sq_nonneg L
  have hD : L ^ 2 < w.V (K + d) - w.V K := by linarith
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Real.sqrt (w.V (K + d) - w.V K) := ⟨_, rfl⟩
  have hRR : R ^ 2 = w.V (K + d) - w.V K := by
    rw [hRdef]
    exact Real.sq_sqrt (by linarith)
  have hRL : L < R := by
    rw [hRdef]
    exact Real.lt_sqrt_of_sq_lt hD
  have hR0 : 0 < R := lt_trans hL0 hRL
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = Real.sqrt (w.V (K + d)) := ⟨_, rfl⟩
  have hQQ : Q ^ 2 = w.V (K + d) := by
    rw [hQdef]
    exact Real.sq_sqrt (w.hV (K + d)).le
  have hQ2 : Q ≤ 2 * R := by
    have h3 : Q ^ 2 ≤ 4 * R ^ 2 := by
      rw [hRR, hQQ]
      linarith
    by_contra hc
    have hc' := not_le.mp hc
    have h4 := mul_self_lt_mul_self (by linarith : (0 : ℝ) ≤ 2 * R) hc'
    nlinarith
  have habs : |(cnt K s : ℝ) - w.V K| ≤ Q := by
    rw [hQdef]
    exact Real.abs_le_sqrt (by linarith)
  have hσn : -Q ≤ σ * ((cnt K s : ℝ) - w.V K) := by
    have h3 := abs_le.mp habs
    have h4 := h3.1
    have h5 := h3.2
    rcases hσ with e | e <;> rw [e] <;> linarith
  obtain ⟨v, hv0, hv1, hvR⟩ : ∃ v : ℝ, 0 < v ∧ v < 1 ∧ v * R = L :=
    ⟨L / R, div_pos hL0 hR0, (div_lt_one hR0).mpr hRL, div_mul_cancel₀ _ hR0.ne'⟩
  have hz : 0 < 1 + σ * v := by
    rcases hσ with e | e <;> rw [e] <;> linarith
  have hexp : (w.V (K + d) - w.V K) * (1 + σ * v - 1) ^ 2 = L ^ 2 := by
    rw [← hRR, ← hvR]
    rcases hσ with e | e <;> rw [e] <;> ring
  have hin : ∀ ω ∈ cyl K s,
      1 / 2 * ((1 + σ * v) ^ cnt K s
        * Real.exp ((w.V (K + d) - w.V K) * (1 + σ * v - 1)))
        < (1 + σ * v) ^ cnt (K + d) ω → ω ∈ Exc w σ M (K + d) := by
    intro ω hω hlt
    obtain ⟨N, hN⟩ := cnt_le K d ω
    rw [cnt_cyl hω] at hN
    have e : (w.V (K + d) - w.V K) * (1 + σ * v - 1) = R ^ 2 * (σ * v) := by
      rw [hRR]
      ring
    rw [hN, pow_add, e] at hlt
    have hp : 0 < (1 + σ * v) ^ cnt K s := pow_pos hz _
    have h1 : (1 + σ * v) ^ cnt K s * (1 / 2 * Real.exp (R ^ 2 * (σ * v)))
        < (1 + σ * v) ^ cnt K s * (1 + σ * v) ^ N := by
      calc (1 + σ * v) ^ cnt K s * (1 / 2 * Real.exp (R ^ 2 * (σ * v)))
          = 1 / 2 * ((1 + σ * v) ^ cnt K s * Real.exp (R ^ 2 * (σ * v))) :=
            mul_left_comm _ _ _
        _ < _ := hlt
    have h2 := lt_of_mul_lt_mul_left h1 hp.le
    have h3 := dev σ hσ R (2 * M + 2) v N (by linarith) (hvR.trans hL) hv0 hv1 h2
    show M * Real.sqrt (w.V (K + d)) < σ * ((cnt (K + d) ω : ℝ) - w.V (K + d))
    rw [← hQdef, hN, Nat.cast_add]
    have e2 : σ * ((cnt K s : ℝ) + (N : ℝ) - w.V (K + d))
        = σ * ((N : ℝ) - R ^ 2) + σ * ((cnt K s : ℝ) - w.V K) := by
      rw [hRR]
      ring
    rw [e2]
    have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ M + 1)
      (by linarith : (0 : ℝ) ≤ 2 * R - Q)
    nlinarith [h3, h4, hσn]
  have h := pz w (1 + σ * v) hz K d s (Exc w σ M (K + d)) (Exc_meas w σ M (K + d)) hin
  rw [hexp] at h
  exact h

/-! ### From a uniform chance to certainty -/

def fillZ (K : ℕ) (e : Fin (K + 1) → ℕ) : ℕ → ℕ :=
  fun i => if h : i < K + 1 then e ⟨i, h⟩ else 0

lemma fillZ_lt (K : ℕ) (e : Fin (K + 1) → ℕ) (i : ℕ) (h : i < K + 1) :
    fillZ K e i = e ⟨i, h⟩ := by
  unfold fillZ
  exact dif_pos h

lemma glue (w : World) (K : ℕ) (A G : Set (ℕ → ℕ)) (hA : MeasurableSet A)
    (hG : MeasurableSet G)
    (hdep : ∀ ω ω' : ℕ → ℕ, (∀ i ∈ Finset.range (K + 1), ω i = ω' i) → ω ∈ A → ω' ∈ A)
    (C0 : ENNReal)
    (h : ∀ s, w.P (cyl K s) ≤ C0 * w.P (cyl K s \ G)) :
    w.P A ≤ C0 * w.P (A \ G) := by
  have hcov : A ⊆ ⋃ e : Fin (K + 1) → ℕ, (cyl K (fillZ K e) ∩ A) := by
    intro ω hω
    refine Set.mem_iUnion.mpr ⟨fun i => ω i, ?_, hω⟩
    show ∀ i ∈ Finset.range (K + 1), ω i = fillZ K (fun i => ω i) i
    intro i hi
    rw [fillZ_lt K _ i (Finset.mem_range.mp hi)]
  have hd : Pairwise (Function.onFun Disjoint
      (fun e : Fin (K + 1) → ℕ => cyl K (fillZ K e) ∩ (A \ G))) := by
    intro e e' hne
    show Disjoint (cyl K (fillZ K e) ∩ (A \ G)) (cyl K (fillZ K e') ∩ (A \ G))
    refine Set.disjoint_left.mpr (fun ω h1 h2 => hne ?_)
    have h1' : ∀ i ∈ Finset.range (K + 1), ω i = fillZ K e i := h1.1
    have h2' : ∀ i ∈ Finset.range (K + 1), ω i = fillZ K e' i := h2.1
    funext i
    have a := h1' i.1 (Finset.mem_range.mpr i.2)
    have b := h2' i.1 (Finset.mem_range.mpr i.2)
    rw [fillZ_lt K e i.1 i.2] at a
    rw [fillZ_lt K e' i.1 i.2] at b
    exact a.symm.trans b
  have hsum : ∑' e : Fin (K + 1) → ℕ, w.P (cyl K (fillZ K e) ∩ (A \ G))
      ≤ w.P (A \ G) := by
    rw [← measure_iUnion hd (fun e => (cyl_meas _ _).inter (hA.diff hG))]
    exact measure_mono (Set.iUnion_subset (fun e => Set.inter_subset_right))
  have hterm : ∀ e : Fin (K + 1) → ℕ, w.P (cyl K (fillZ K e) ∩ A)
      ≤ C0 * w.P (cyl K (fillZ K e) ∩ (A \ G)) := by
    intro e
    by_cases hne : (cyl K (fillZ K e) ∩ A).Nonempty
    · obtain ⟨ω, h1, h2⟩ := hne
      have h1' : ∀ i ∈ Finset.range (K + 1), ω i = fillZ K e i := h1
      have hsub : cyl K (fillZ K e) ⊆ A := by
        intro ω' hω'
        have h3 : ∀ i ∈ Finset.range (K + 1), ω' i = fillZ K e i := hω'
        exact hdep ω ω' (fun i hi => (h1' i hi).trans (h3 i hi).symm) h2
      have hsub2 : cyl K (fillZ K e) \ G ⊆ cyl K (fillZ K e) ∩ (A \ G) :=
        fun ω' hω' => ⟨hω'.1, hsub hω'.1, hω'.2⟩
      exact (measure_mono Set.inter_subset_left).trans
        ((h (fillZ K e)).trans (mul_le_mul' le_rfl (measure_mono hsub2)))
    · have he : cyl K (fillZ K e) ∩ A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [he, measure_empty]
      first
        | exact zero_le _
        | simp
  calc w.P A ≤ w.P (⋃ e : Fin (K + 1) → ℕ, (cyl K (fillZ K e) ∩ A)) := measure_mono hcov
    _ ≤ ∑' e : Fin (K + 1) → ℕ, w.P (cyl K (fillZ K e) ∩ A) := measure_iUnion_le _
    _ ≤ ∑' e : Fin (K + 1) → ℕ, C0 * w.P (cyl K (fillZ K e) ∩ (A \ G)) :=
        ENNReal.tsum_le_tsum hterm
    _ = C0 * ∑' e : Fin (K + 1) → ℕ, w.P (cyl K (fillZ K e) ∩ (A \ G)) :=
        ENNReal.tsum_mul_left
    _ ≤ C0 * w.P (A \ G) := mul_le_mul' le_rfl hsum

lemma P_univ_ne_top (w : World) : w.P Set.univ ≠ ⊤ := by
  have hc : (Set.univ : Set (ℕ → ℕ)) ⊆ ⋃ n : ℕ, cyl 0 (fun _ => n) := by
    intro ω _
    refine Set.mem_iUnion.mpr ⟨ω 0, ?_⟩
    show ∀ i ∈ Finset.range (0 + 1), ω i = ω 0
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h0 : i = 0 := by omega
    rw [h0]
  have hterm : ∀ n : ℕ, w.P (cyl 0 (fun _ => n))
      = ENNReal.ofReal (poisL (dV w.V 0) n * 1 ^ n) := by
    intro n
    have h : w.P (cyl 0 (fun _ => n)) = ENNReal.ofReal
        (∏ i ∈ Finset.range (0 + 1), poisL (dV w.V i) n) := w.law 0 (fun _ => n)
    have e : ∏ i ∈ Finset.range (0 + 1), poisL (dV w.V i) n
        = poisL (dV w.V 0) n * 1 ^ n := by
      rw [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, one_pow, mul_one]
    rw [h, e]
  have hle : w.P Set.univ ≤ ∑' n : ℕ, ENNReal.ofReal (poisL (dV w.V 0) n * 1 ^ n) :=
    (measure_mono hc).trans
      ((measure_iUnion_le _).trans (le_of_eq (tsum_congr hterm)))
  rw [pois_pgf _ 1 (dVw_pos w 0).le zero_le_one] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

def Never (E : ℕ → Set (ℕ → ℕ)) (K0 : ℕ) : Set (ℕ → ℕ) :=
  {ω | ∀ k, K0 ≤ k → ω ∉ E k}

def NotYet (E : ℕ → Set (ℕ → ℕ)) (K0 n : ℕ) : Set (ℕ → ℕ) :=
  {ω | ∀ k, K0 ≤ k → k ≤ K0 + n → ω ∉ E k}

lemma Never_meas (E : ℕ → Set (ℕ → ℕ)) (hE : ∀ k, MeasurableSet (E k)) (K0 : ℕ) :
    MeasurableSet (Never E K0) := by
  have h : Never E K0 = ⋂ k, ⋂ (_ : K0 ≤ k), (E k)ᶜ := by
    ext ω
    simp [Never]
  rw [h]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ => (hE k).compl))

lemma NotYet_meas (E : ℕ → Set (ℕ → ℕ)) (hE : ∀ k, MeasurableSet (E k)) (K0 n : ℕ) :
    MeasurableSet (NotYet E K0 n) := by
  have h : NotYet E K0 n = ⋂ k, ⋂ (_ : K0 ≤ k), ⋂ (_ : k ≤ K0 + n), (E k)ᶜ := by
    ext ω
    simp [NotYet]
  rw [h]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iInter
    (fun _ => MeasurableSet.iInter (fun _ => (hE k).compl)))

lemma tail_null (w : World) (E : ℕ → Set (ℕ → ℕ)) (hE : ∀ k, MeasurableSet (E k))
    (hdep : ∀ (k : ℕ) (ω ω' : ℕ → ℕ),
      (∀ i ∈ Finset.range (k + 1), ω i = ω' i) → ω ∈ E k → ω' ∈ E k)
    (C0 : ENNReal) (hC : C0 ≠ ⊤)
    (hstep : ∀ (K : ℕ) (s : ℕ → ℕ),
      ∃ d, w.P (cyl K s) ≤ C0 * w.P (cyl K s ∩ E (K + d))) (K0 : ℕ) :
    w.P (Never E K0) = 0 := by
  have hGm := Never_meas E hE K0
  have hAm := NotYet_meas E hE K0
  have hineq : ∀ n, w.P (Never E K0) ≤ C0 * w.P (NotYet E K0 n \ Never E K0) := by
    intro n
    have hsub : Never E K0 ⊆ NotYet E K0 n := by
      intro ω hω
      have h1 : ∀ k, K0 ≤ k → ω ∉ E k := hω
      show ∀ k, K0 ≤ k → k ≤ K0 + n → ω ∉ E k
      exact fun k hk _ => h1 k hk
    refine (measure_mono hsub).trans
      (glue w (K0 + n) (NotYet E K0 n) (Never E K0) (hAm n) hGm ?_ C0 ?_)
    · intro ω ω' hag hω
      have h1 : ∀ k, K0 ≤ k → k ≤ K0 + n → ω ∉ E k := hω
      show ∀ k, K0 ≤ k → k ≤ K0 + n → ω' ∉ E k
      intro k hk hkn hE'
      refine h1 k hk hkn (hdep k ω' ω (fun i hi => ?_) hE')
      have hi' := Finset.mem_range.mp hi
      exact (hag i (Finset.mem_range.mpr (by omega))).symm
    · intro s
      obtain ⟨d, hd⟩ := hstep (K0 + n) s
      refine hd.trans (mul_le_mul' le_rfl (measure_mono ?_))
      intro ω hω
      refine ⟨hω.1, fun hG => ?_⟩
      have h1 : ∀ k, K0 ≤ k → ω ∉ E k := hG
      exact h1 (K0 + n + d) (by omega) hω.2
  have hanti : Antitone (fun n => NotYet E K0 n \ Never E K0) := by
    intro m n hmn
    show NotYet E K0 n \ Never E K0 ⊆ NotYet E K0 m \ Never E K0
    intro ω hω
    have h1 : ∀ k, K0 ≤ k → k ≤ K0 + n → ω ∉ E k := hω.1
    have h2 : ω ∈ NotYet E K0 m := by
      show ∀ k, K0 ≤ k → k ≤ K0 + m → ω ∉ E k
      exact fun k hk hkm => h1 k hk (by omega)
    exact ⟨h2, hω.2⟩
  have hempty : (⋂ n, (NotYet E K0 n \ Never E K0)) = ∅ := by
    refine Set.subset_empty_iff.mp (fun ω hω => ?_)
    have h := Set.mem_iInter.mp hω
    have hG : ω ∈ Never E K0 := by
      show ∀ k, K0 ≤ k → ω ∉ E k
      intro k hk
      have h1 : ∀ j, K0 ≤ j → j ≤ K0 + k → ω ∉ E j := (h k).1
      exact h1 k hk (by omega)
    exact ((h 0).2 hG).elim
  have hfin : ∃ n, w.P (NotYet E K0 n \ Never E K0) ≠ ⊤ :=
    ⟨0, ne_top_of_le_ne_top (P_univ_ne_top w) (measure_mono (Set.subset_univ _))⟩
  have ht : Filter.Tendsto (fun n => w.P (NotYet E K0 n \ Never E K0)) Filter.atTop
      (nhds (w.P (⋂ n, (NotYet E K0 n \ Never E K0)))) := by
    first
      | exact tendsto_measure_iInter_atTop
          (fun n => ((hAm n).diff hGm).nullMeasurableSet) hanti hfin
      | exact tendsto_measure_iInter
          (fun n => ((hAm n).diff hGm).nullMeasurableSet) hanti hfin
      | exact tendsto_measure_iInter (fun n => (hAm n).diff hGm) hanti hfin
  rw [hempty, measure_empty] at ht
  have ht2 := ENNReal.Tendsto.const_mul (a := C0) ht (Or.inr hC)
  have hle : w.P (Never E K0) ≤ C0 * 0 := ge_of_tendsto' ht2 hineq
  rw [mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

lemma exc (w : World) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (M : ℝ) (hM : 0 ≤ M) :
    ∀ᵐ ω ∂w.P, ∀ K : ℕ, ∃ k, K ≤ k ∧
      M * Real.sqrt (w.V k) < σ * ((cnt k ω : ℝ) - w.V k) := by
  refine ae_all_iff.mpr (fun K => ?_)
  have h0 := tail_null w (Exc w σ M) (Exc_meas w σ M) (Exc_dep w σ M)
    (ENNReal.ofReal (4 * Real.exp ((9 * (2 * M + 2) + 8) ^ 2))) ENNReal.ofReal_ne_top
    (step w σ hσ M hM) K
  refine ae_iff.mpr (measure_mono_null ?_ h0)
  intro ω hω
  have hω' : ¬ ∃ k, K ≤ k ∧
      M * Real.sqrt (w.V k) < σ * ((cnt k ω : ℝ) - w.V k) := hω
  show ∀ k, K ≤ k → ω ∉ Exc w σ M k
  intro k hk hEk
  exact hω' ⟨k, hk, hEk⟩

/-! ### Back to dark energy -/

lemma big (ρ V S α m x : ℝ) (hρ : 0 < ρ) (hV : 0 < V) (hS : 0 < S) (hSS : S * S = V)
    (ha : 0 < α) (hc : ρ ^ 2 / 100 ≤ α ^ 2 / V) (hm : 0 ≤ m) (hx : 10 * m * S < x) :
    m * ρ < α * (x / V) := by
  have hc' : ρ ^ 2 / 100 * V ≤ α ^ 2 := (le_div_iff₀ hV).mp hc
  have h1 : ρ * S ≤ 10 * α := by
    by_contra h
    have h' := not_le.mp h
    have h2 := mul_self_lt_mul_self (by linarith : (0 : ℝ) ≤ 10 * α) h'
    rw [← hSS] at hc'
    nlinarith
  have a1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm hS.le)
  have a2 := mul_lt_mul_of_pos_left hx ha
  have hVe : m * ρ * V = m * S * (ρ * S) := by
    linear_combination (-(m * ρ)) * hSS
  have e : α * (x / V) = α * x / V := by ring
  rw [e, lt_div_iff₀ hV, hVe]
  calc m * S * (ρ * S) ≤ m * S * (10 * α) := a1
    _ = α * (10 * m * S) := by ring
    _ < α * x := a2

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨α, hα0, hL, hC, _⟩ := hw
  obtain ⟨τ, hτ, hτα⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * α := by
    rcases lt_or_gt_of_ne hα0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hτ' : -τ = 1 ∨ -τ = -1 := by
    rcases hτ with e | e
    · right
      rw [e]
    · left
      rw [e]
      norm_num
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ᵐ ω ∂w.P, ∀ (m : ℕ) (K : ℕ), ∃ k, K ≤ k ∧
      10 * (m : ℝ) * Real.sqrt (w.V k) < σ * ((cnt k ω : ℝ) - w.V k) :=
    fun σ hσ => ae_all_iff.mpr (fun m => exc w σ hσ (10 * (m : ℝ)) (by positivity))
  have hLall : ∀ᵐ ω ∂w.P, ∀ k,
      w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k) := ae_all_iff.mpr hL
  have hcomp : ∀ k, w.rhoM k ^ 2 / 100 ≤ (τ * α) ^ 2 / w.V k := by
    intro k
    have e : (τ * α) ^ 2 = α ^ 2 := by
      rcases hτ with e | e <;> rw [e] <;> ring
    rw [e]
    exact (hC k).1
  have hgoal : ∀ᵐ ω ∂w.P, SwingsForever w ω := by
    filter_upwards [hLall, key τ hτ, key (-τ) hτ'] with ω h1 h2 h3
    intro M K
    obtain ⟨m, hm⟩ := exists_nat_ge M
    constructor
    · obtain ⟨k, hk, hx⟩ := h2 m K
      refine ⟨k, hk, ?_⟩
      have hb := big (w.rhoM k) (w.V k) (Real.sqrt (w.V k)) (τ * α) (m : ℝ)
        (τ * ((cnt k ω : ℝ) - w.V k)) (w.hrhoM k) (w.hV k) (Real.sqrt_pos.mpr (w.hV k))
        (Real.mul_self_sqrt (w.hV k).le) hτα (hcomp k) (Nat.cast_nonneg m) hx
      have e : τ * α * (τ * ((cnt k ω : ℝ) - w.V k) / w.V k) = w.rhoL k ω := by
        rw [h1 k]
        rcases hτ with e | e <;> rw [e] <;> ring
      rw [e] at hb
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (w.hrhoM k).le) hb
    · obtain ⟨k, hk, hx⟩ := h3 m K
      refine ⟨k, hk, ?_⟩
      have hb := big (w.rhoM k) (w.V k) (Real.sqrt (w.V k)) (τ * α) (m : ℝ)
        (-τ * ((cnt k ω : ℝ) - w.V k)) (w.hrhoM k) (w.hV k) (Real.sqrt_pos.mpr (w.hV k))
        (Real.mul_self_sqrt (w.hV k).le) hτα (hcomp k) (Nat.cast_nonneg m) hx
      have e : τ * α * (-τ * ((cnt k ω : ℝ) - w.V k) / w.V k) = -w.rhoL k ω := by
        rw [h1 k]
        rcases hτ with e | e <;> rw [e] <;> ring
      rw [e] at hb
      have h4 := mul_le_mul_of_nonneg_right hm (w.hrhoM k).le
      linarith
  exact hgoal

/-- Same expansion, matter and sprinkling, but dark energy is `(-1)^k rhoM`: exactly as large
as matter at every epoch and changing sign at every step, with no Poisson noise. -/
def W2 : World where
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
  refine ⟨W2, fun h => ?_⟩
  have h' : ∀ᵐ ω ∂Pw, SwingsForever W2 ω := h
  have h0 : Pw {ω | ¬ SwingsForever W2 ω} = 0 := ae_iff.mp h'
  have hsub : {ω : ℕ → ℕ | ∀ i ∈ Finset.range (0 + 1), ω i = (fun _ : ℕ => (0 : ℕ)) i}
      ⊆ {ω | ¬ SwingsForever W2 ω} := by
    intro ω _
    show ¬ SwingsForever W2 ω
    intro hs
    obtain ⟨k, _, hk⟩ := (hs 1 0).1
    have hk' : 1 * rhoM0 k < (-1 : ℝ) ^ k * rhoM0 k := hk
    have hpos := rhoM0_pos k
    rcases neg_one_pow_eq_or ℝ k with e | e
    · rw [e] at hk'
      exact lt_irrefl _ hk'
    · rw [e] at hk'
      linarith
  have hlt : 0 < Pw {ω | ¬ SwingsForever W2 ω} :=
    lt_of_lt_of_le (cyl_pos 0 (fun _ => 0)) (measure_mono hsub)
  rw [h0] at hlt
  exact lt_irrefl _ hlt
