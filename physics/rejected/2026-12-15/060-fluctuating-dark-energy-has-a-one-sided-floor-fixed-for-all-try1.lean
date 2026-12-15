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

/-- In the history `ω`, the signs of the dark energy at epochs `0, ..., K` are exactly those
listed by `σ` (`true` for strictly positive, `false` for strictly negative). -/
def SignRecord (w : World) (K : ℕ) (σ : ℕ → Bool) (ω : ℕ → ℕ) : Prop :=
  ∀ k ≤ K, (σ k = true → 0 < w.rhoL k ω) ∧ (σ k = false → w.rhoL k ω < 0)

/-- There is one preferred sign `s` such that
(1) on the side opposite to `s`, dark energy has a floor: the bound read off at any epoch `j`
    holds almost surely at every epoch `k`;
(2) on the side of `s` there is no ceiling: after any finite sign record, dark energy exceeds
    the ambient density by any prescribed factor `M` with positive probability. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (∀ j k : ℕ, ∀ᵐ ω ∂w.P,
      -(10 * Real.sqrt (w.V j) * w.rhoM j) ≤ s * w.rhoL k ω) ∧
    (∀ (K : ℕ) (σ : ℕ → Bool) (M : ℝ),
      0 < w.P {ω | SignRecord w K σ ω ∧ M * w.rhoM (K + 1) < s * w.rhoL (K + 1) ω})

-- @@ Proof
open MeasureTheory

lemma exists_of_pos {P : Measure (ℕ → ℕ)} {S : Set (ℕ → ℕ)} {p : (ℕ → ℕ) → Prop}
    (hS : 0 < P S) (hp : ∀ᵐ ω ∂P, p ω) : ∃ ω, ω ∈ S ∧ p ω := by
  by_contra hne
  have hsub : S ⊆ {ω | ¬ p ω} := fun ω hω hpω => hne ⟨ω, hω, hpω⟩
  have h0 : P {ω | ¬ p ω} = 0 := ae_iff.mp hp
  have hle : P S ≤ 0 := (measure_mono hsub).trans h0.le
  exact absurd hS (not_lt.mpr hle)

lemma pos_of_ae {P : Measure (ℕ → ℕ)} {S T : Set (ℕ → ℕ)} {p : (ℕ → ℕ) → Prop}
    (hS : 0 < P S) (hp : ∀ᵐ ω ∂P, p ω) (h : ∀ ω ∈ S, p ω → ω ∈ T) : 0 < P T := by
  have h0 : P {ω | ¬ p ω} = 0 := ae_iff.mp hp
  have hsub : S ⊆ T ∪ {ω | ¬ p ω} := by
    intro ω hω
    by_cases hpω : p ω
    · exact Or.inl (h ω hω hpω)
    · exact Or.inr hpω
  have hle : P S ≤ P T := by
    calc P S ≤ P (T ∪ {ω | ¬ p ω}) := measure_mono hsub
      _ ≤ P T + P {ω | ¬ p ω} := measure_union_le _ _
      _ = P T := by rw [h0, add_zero]
  exact lt_of_lt_of_le hS hle

lemma fl_eq (a V n : ℝ) : a * ((n - V) / V) = a / V * (n - V) := by ring

lemma fl_pos {a V n : ℝ} (ha : 0 < a) (hV : 0 < V) :
    0 < a * ((n - V) / V) ↔ V < n := by
  have hc : 0 < a / V := div_pos ha hV
  rw [fl_eq]
  constructor
  · intro h
    by_contra hn
    have hn' : 0 ≤ V - n := by linarith [not_lt.mp hn]
    have h2 := mul_nonneg hc.le hn'
    have h3 : a / V * (V - n) = -(a / V * (n - V)) := by ring
    rw [h3] at h2
    linarith
  · intro h
    exact mul_pos hc (by linarith)

lemma fl_neg {a V n : ℝ} (ha : 0 < a) (hV : 0 < V) :
    a * ((n - V) / V) < 0 ↔ n < V := by
  have hc : 0 < a / V := div_pos ha hV
  rw [fl_eq]
  constructor
  · intro h
    by_contra hn
    have hn' : 0 ≤ n - V := by linarith [not_lt.mp hn]
    have h2 := mul_nonneg hc.le hn'
    linarith
  · intro h
    have hn' : 0 < V - n := by linarith
    have h2 := mul_pos hc hn'
    have h3 : a / V * (V - n) = -(a / V * (n - V)) := by ring
    rw [h3] at h2
    linarith

lemma fl_big {a V L M : ℝ} (ha : 0 < a) (hV : 0 < V) (h : V + M * V / a < L) :
    M < a * ((L - V) / V) := by
  have hc : 0 < a / V := div_pos ha hV
  have ha0 : a ≠ 0 := ha.ne'
  have hV0 : V ≠ 0 := hV.ne'
  have h1 : M * V / a < L - V := by linarith
  have h3 := mul_lt_mul_of_pos_left h1 hc
  have e : a / V * (M * V / a) = M := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e] at h3
  rw [fl_eq]
  exact h3

lemma fl_floor {a V N : ℝ} (ha : 0 < a) (hV : 0 < V) (hN : 0 ≤ N) :
    -a ≤ a * ((N - V) / V) := by
  have e : a * ((N - V) / V) = a / V * N - a * (V / V) := by ring
  rw [e, div_self hV.ne', mul_one]
  have h := mul_nonneg (div_pos ha hV).le hN
  linarith

lemma coupling_le (w : World) {α : ℝ} (j : ℕ)
    (h : α ^ 2 / w.V j ≤ 100 * w.rhoM j ^ 2) :
    |α| ≤ 10 * Real.sqrt (w.V j) * w.rhoM j := by
  have hV := w.hV j
  have hr := w.hrhoM j
  have h1 : α ^ 2 ≤ 100 * w.rhoM j ^ 2 * w.V j := (div_le_iff₀ hV).mp h
  have hb : 0 ≤ 10 * Real.sqrt (w.V j) * w.rhoM j :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hr.le
  by_contra hn
  have h2 := mul_self_lt_mul_self hb (not_le.mp hn)
  rw [abs_mul_abs_self] at h2
  have e : 10 * Real.sqrt (w.V j) * w.rhoM j * (10 * Real.sqrt (w.V j) * w.rhoM j)
      = 100 * w.rhoM j ^ 2 * (Real.sqrt (w.V j) * Real.sqrt (w.V j)) := by ring
  rw [e, Real.mul_self_sqrt hV.le] at h2
  have e2 : α ^ 2 = α * α := by ring
  rw [e2] at h1
  exact absurd h2 (not_lt.mpr h1)

lemma dV_pos (w : World) (i : ℕ) : 0 < dV w.V i := by
  cases i with
  | zero =>
    have e : dV w.V 0 = w.V 0 := by first | rfl | simp [dV]
    rw [e]
    exact w.hV 0
  | succ i =>
    have e : dV w.V (i + 1) = w.V (i + 1) - w.V i := by first | rfl | simp [dV]
    rw [e]
    linarith [w.hVgrow i]

lemma world_cyl_pos (w : World) (k : ℕ) (s : ℕ → ℕ) :
    0 < w.P {ω | ∀ i ∈ Finset.range (k + 1), ω i = s i} := by
  rw [w.law]
  apply ENNReal.ofReal_pos.mpr
  apply Finset.prod_pos
  intro i _
  exact poisL_pos (dV_pos w i) (s i)

lemma cnt_agree {n k : ℕ} {ω s : ℕ → ℕ}
    (h : ∀ i ∈ Finset.range (n + 1), ω i = s i) (hk : k ≤ n) : cnt k ω = cnt k s := by
  unfold cnt
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  exact h i (Finset.mem_range.mpr (by omega))

/-- Shell counts realising prescribed cumulative counts `c`. -/
def shl (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | k + 1 => c (k + 1) - c k

lemma cnt_shl (c : ℕ → ℕ) (hc : ∀ k, c k ≤ c (k + 1)) (k : ℕ) : cnt k (shl c) = c k := by
  induction k with
  | zero => simp [cnt, shl]
  | succ k ih =>
    rw [cnt_succ, ih]
    have e : shl c (k + 1) = c (k + 1) - c k := by first | rfl | simp [shl]
    rw [e]
    have := hc k
    omega

/-- The integer below the mean volume used for a negative sign. -/
def lo (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => m k

lemma lo_succ (m : ℕ → ℕ) (k : ℕ) : lo m (k + 1) = m k := by
  first | rfl | simp [lo]

lemma lo_zero (m : ℕ → ℕ) : lo m 0 = 0 := by
  first | rfl | simp [lo]

lemma lo_le {m : ℕ → ℕ} (hm : ∀ k, m k < m (k + 1)) (k : ℕ) : lo m k ≤ m k := by
  cases k with
  | zero =>
    rw [lo_zero]
    exact Nat.zero_le _
  | succ k =>
    rw [lo_succ]
    exact (hm k).le

/-- Target cumulative counts: the sign pattern `τ` up to epoch `K`, then `L`. -/
def tgt (m : ℕ → ℕ) (τ : ℕ → Bool) (K L : ℕ) (k : ℕ) : ℕ :=
  if k ≤ K then (if τ k = true then m k else lo m k) else L

lemma tgt_mono {m : ℕ → ℕ} (hm : ∀ k, m k < m (k + 1)) (τ : ℕ → Bool) {K L : ℕ}
    (hL : m K ≤ L) (k : ℕ) : tgt m τ K L k ≤ tgt m τ K L (k + 1) := by
  have up : ∀ j, j ≤ K → tgt m τ K L j ≤ m j := by
    intro j hj
    unfold tgt
    rw [if_pos hj]
    split_ifs
    · exact le_rfl
    · exact lo_le hm j
  have dn : ∀ j, j ≤ K → lo m j ≤ tgt m τ K L j := by
    intro j hj
    unfold tgt
    rw [if_pos hj]
    split_ifs
    · exact lo_le hm j
    · exact le_rfl
  have out : ∀ j, ¬ j ≤ K → tgt m τ K L j = L := by
    intro j hj
    unfold tgt
    exact if_neg hj
  by_cases h1 : k + 1 ≤ K
  · have u := up k (by omega)
    have d := dn (k + 1) h1
    rw [lo_succ] at d
    exact u.trans d
  · rw [out (k + 1) h1]
    by_cases h2 : k ≤ K
    · have hk : k = K := by omega
      have u := up k h2
      have hmk : m k ≤ L := by
        rw [hk]
        exact hL
      exact u.trans hmk
    · exact (out k h2).le

/-- Sign flips between neighbours give every finite sign pattern followed by any excess. -/
lemma core (w : World) {a s : ℝ} (ha : 0 < a)
    (h1 : ∀ k, ∀ᵐ ω ∂w.P,
      s * w.rhoL k ω = a * (((cnt k ω : ℝ) - w.V k) / w.V k))
    (h3 : ∀ k, 0 < w.P {ω | 0 < s * w.rhoL k ω ∧ s * w.rhoL (k + 1) ω < 0})
    (K : ℕ) (τ : ℕ → Bool) (M : ℝ) :
    0 < w.P {ω | (∀ k ≤ K, (τ k = true → 0 < s * w.rhoL k ω) ∧
      (τ k = false → s * w.rhoL k ω < 0)) ∧ M < s * w.rhoL (K + 1) ω} := by
  have gap : ∀ k, ∃ m : ℕ, w.V k < (m : ℝ) ∧ (m : ℝ) < w.V (k + 1) := by
    intro k
    obtain ⟨ω, hω, e0, e1⟩ := exists_of_pos (h3 k) ((h1 k).and (h1 (k + 1)))
    have hω' : 0 < s * w.rhoL k ω ∧ s * w.rhoL (k + 1) ω < 0 := hω
    obtain ⟨hp, hn⟩ := hω'
    rw [e0] at hp
    rw [e1] at hn
    have hp' := (fl_pos ha (w.hV k)).mp hp
    have hn' := (fl_neg ha (w.hV (k + 1))).mp hn
    have hcN : cnt k ω ≤ cnt (k + 1) ω := by
      rw [cnt_succ]
      exact Nat.le_add_right _ _
    have hc : (cnt k ω : ℝ) ≤ (cnt (k + 1) ω : ℝ) := by exact_mod_cast hcN
    exact ⟨cnt k ω, hp', lt_of_le_of_lt hc hn'⟩
  choose m hm1 hm2 using gap
  have hm : ∀ k, m k < m (k + 1) := by
    intro k
    have h : (m k : ℝ) < (m (k + 1) : ℝ) := (hm2 k).trans (hm1 (k + 1))
    exact_mod_cast h
  have hlo : ∀ k, (lo m k : ℝ) < w.V k := by
    intro k
    cases k with
    | zero =>
      rw [lo_zero, Nat.cast_zero]
      exact w.hV 0
    | succ k =>
      rw [lo_succ]
      exact hm2 k
  obtain ⟨L0, hL0⟩ := exists_nat_gt (w.V (K + 1) + M * w.V (K + 1) / a)
  obtain ⟨L, hLm, hLbig⟩ : ∃ L : ℕ, m K ≤ L ∧
      w.V (K + 1) + M * w.V (K + 1) / a < (L : ℝ) := by
    refine ⟨L0 + m K, Nat.le_add_left _ _, ?_⟩
    have h : (L0 : ℝ) ≤ ((L0 + m K : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right L0 (m K)
    exact lt_of_lt_of_le hL0 h
  have hall : ∀ᵐ ω ∂w.P, ∀ k,
      s * w.rhoL k ω = a * (((cnt k ω : ℝ) - w.V k) / w.V k) := ae_all_iff.mpr h1
  refine pos_of_ae (world_cyl_pos w (K + 1) (shl (tgt m τ K L))) hall ?_
  intro ω hω he
  have hω' : ∀ i ∈ Finset.range (K + 1 + 1), ω i = shl (tgt m τ K L) i := hω
  have he' : ∀ k, s * w.rhoL k ω = a * (((cnt k ω : ℝ) - w.V k) / w.V k) := he
  have hN : ∀ k, k ≤ K + 1 → cnt k ω = tgt m τ K L k := fun k hk =>
    (cnt_agree hω' hk).trans (cnt_shl _ (tgt_mono hm τ hLm) k)
  show (∀ k ≤ K, (τ k = true → 0 < s * w.rhoL k ω) ∧
      (τ k = false → s * w.rhoL k ω < 0)) ∧ M < s * w.rhoL (K + 1) ω
  refine ⟨fun k hk => ⟨fun ht => ?_, fun ht => ?_⟩, ?_⟩
  · have ec : tgt m τ K L k = m k := by
      unfold tgt
      rw [if_pos hk, if_pos ht]
    rw [he' k, hN k (by omega), ec]
    exact (fl_pos ha (w.hV k)).mpr (hm1 k)
  · have hne : ¬ (τ k = true) := by simp [ht]
    have ec : tgt m τ K L k = lo m k := by
      unfold tgt
      rw [if_pos hk, if_neg hne]
    rw [he' k, hN k (by omega), ec]
    exact (fl_neg ha (w.hV k)).mpr (hlo k)
  · have hne : ¬ (K + 1 ≤ K) := by omega
    have ec : tgt m τ K L (K + 1) = L := by
      unfold tgt
      exact if_neg hne
    rw [he' (K + 1), hN (K + 1) le_rfl, ec]
    exact fl_big ha (w.hV (K + 1)) hLbig

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨α, hα, h1, h2, h3⟩
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have ha : 0 < -α := by linarith
    have hs : ∀ k, ∀ᵐ ω ∂w.P,
        (-1 : ℝ) * w.rhoL k ω = -α * (((cnt k ω : ℝ) - w.V k) / w.V k) := by
      intro k
      filter_upwards [h1 k] with ω h
      rw [h]
      ring
    have hflip : ∀ k, 0 < w.P {ω | 0 < (-1 : ℝ) * w.rhoL k ω ∧
        (-1 : ℝ) * w.rhoL (k + 1) ω < 0} := by
      intro k
      refine lt_of_lt_of_le (h3 k).2 (measure_mono ?_)
      intro ω hω
      have hω' : w.rhoL k ω < 0 ∧ 0 < w.rhoL (k + 1) ω := hω
      obtain ⟨hx, hy⟩ := hω'
      show 0 < (-1 : ℝ) * w.rhoL k ω ∧ (-1 : ℝ) * w.rhoL (k + 1) ω < 0
      constructor
      · linarith
      · linarith
    have hb : ∀ j, -α ≤ 10 * Real.sqrt (w.V j) * w.rhoM j := by
      intro j
      have h := coupling_le w j (h2 j).2
      rw [abs_of_neg hneg] at h
      exact h
    refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · intro j k
      filter_upwards [hs k] with ω h
      rw [h]
      exact le_trans (neg_le_neg (hb j))
        (fl_floor (N := (cnt k ω : ℝ)) ha (w.hV k) (Nat.cast_nonneg _))
    · intro K σ M
      have hc := core w ha hs hflip K (fun k => !(σ k)) (M * w.rhoM (K + 1))
      refine lt_of_lt_of_le hc (measure_mono ?_)
      rintro ω ⟨hr, hM⟩
      show SignRecord w K σ ω ∧ M * w.rhoM (K + 1) < (-1 : ℝ) * w.rhoL (K + 1) ω
      constructor
      · intro k hk
        constructor
        · intro ht
          have h := (hr k hk).2 (by simp [ht])
          linarith
        · intro ht
          have h := (hr k hk).1 (by simp [ht])
          linarith
      · exact hM
  · have ha : 0 < α := hpos
    have hs : ∀ k, ∀ᵐ ω ∂w.P,
        (1 : ℝ) * w.rhoL k ω = α * (((cnt k ω : ℝ) - w.V k) / w.V k) := by
      intro k
      filter_upwards [h1 k] with ω h
      rw [h, one_mul]
    have hflip : ∀ k, 0 < w.P {ω | 0 < (1 : ℝ) * w.rhoL k ω ∧
        (1 : ℝ) * w.rhoL (k + 1) ω < 0} := by
      intro k
      refine lt_of_lt_of_le (h3 k).1 (measure_mono ?_)
      intro ω hω
      have hω' : 0 < w.rhoL k ω ∧ w.rhoL (k + 1) ω < 0 := hω
      obtain ⟨hx, hy⟩ := hω'
      show 0 < (1 : ℝ) * w.rhoL k ω ∧ (1 : ℝ) * w.rhoL (k + 1) ω < 0
      constructor
      · linarith
      · linarith
    have hb : ∀ j, α ≤ 10 * Real.sqrt (w.V j) * w.rhoM j := by
      intro j
      have h := coupling_le w j (h2 j).2
      rw [abs_of_pos ha] at h
      exact h
    refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · intro j k
      filter_upwards [hs k] with ω h
      rw [h]
      exact le_trans (neg_le_neg (hb j))
        (fl_floor (N := (cnt k ω : ℝ)) ha (w.hV k) (Nat.cast_nonneg _))
    · intro K σ M
      have hc := core w ha hs hflip K σ (M * w.rhoM (K + 1))
      refine lt_of_lt_of_le hc (measure_mono ?_)
      rintro ω ⟨hr, hM⟩
      show SignRecord w K σ ω ∧ M * w.rhoM (K + 1) < (1 : ℝ) * w.rhoL (K + 1) ω
      constructor
      · intro k hk
        constructor
        · intro ht
          have h := (hr k hk).1 ht
          linarith
        · intro ht
          have h := (hr k hk).2 ht
          linarith
      · exact hM

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨W0, ?_⟩
  rintro ⟨s, _, _, h⟩
  have h' := h 0 (fun _ => true) 0
  have hle : W0.P {ω | SignRecord W0 0 (fun _ => true) ω ∧
      0 * W0.rhoM (0 + 1) < s * W0.rhoL (0 + 1) ω} ≤ W0.P ∅ := by
    refine measure_mono ?_
    rintro ω ⟨hr, _⟩
    have hp : 0 < W0.rhoL 0 ω := (hr 0 le_rfl).1 rfl
    have hz : W0.rhoL 0 ω = 0 := rfl
    rw [hz] at hp
    exact (lt_irrefl (0 : ℝ) hp).elim
  rw [measure_empty] at hle
  exact lt_irrefl _ (lt_of_lt_of_le h' hle)
