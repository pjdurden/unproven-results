-- @@ Hyp
/-- A world: the Standard-Model effective Higgs potential, extrapolated with **no new
physics** up to high scales, together with the vacuum-decay data built from it.
Units: `c = 1`, times in years, lengths in light-years. The decay rate `Γ` is the
tunnelling rate per unit four-volume, in yr⁻⁴. -/
structure World : Type where
  /-- SM renormalisation-group-improved effective potential as a function of the Higgs field value. -/
  V : ℝ → ℝ
  /-- Our (electroweak) vacuum expectation value. -/
  v : ℝ
  v_pos : 0 < v
  /-- Modelling assumption: our vacuum is at least a local minimum (it is classically stable). -/
  v_localMin : IsLocalMin V v
  /-- Bubble-nucleation (tunnelling) rate per unit four-volume, in yr⁻⁴. -/
  Γ : ℝ
  Γ_nonneg : 0 ≤ Γ
  /-- Modelling assumption: if our vacuum is the global minimum, nothing exists to tunnel into. -/
  stable_noDecay : (∀ φ, V v ≤ V φ) → Γ = 0
  /-- Speed of a nucleated true-vacuum bubble wall as a function of time since nucleation (units of c). -/
  wallSpeed : ℝ → ℝ
  wall_nonneg : ∀ t, 0 ≤ wallSpeed t
  /-- Causality: the wall is always subluminal. -/
  wall_subluminal : ∀ t, wallSpeed t < 1

/-- The claim (Andreassen–Frost–Schwartz 2017): the electroweak vacuum is metastable,
i.e. there is a lower-energy state, it decays by tunnelling (Γ > 0), the true-vacuum
bubble wall accelerates to the speed of light, and the vacuum lifetime τ, defined by
`Γ · τ⁴ = 1` (one expected bubble in a past light-cone four-volume ~ τ⁴), is about
10^139 years, read here as within one order of magnitude. -/
def Hypothesis (w : World) : Prop :=
  (∃ φ : ℝ, w.V φ < w.V w.v) ∧
  0 < w.Γ ∧
  Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1) ∧
  ∃ τ : ℝ, 0 < τ ∧ w.Γ * τ ^ 4 = 1 ∧ (10 : ℝ) ^ 138 ≤ τ ∧ τ ≤ (10 : ℝ) ^ 140

lemma toyPot_localMin :
    IsLocalMin (fun φ : ℝ => (φ - 1) ^ 2 - (φ - 1) ^ 4) 1 := by
  unfold IsLocalMin IsMinFilter
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h := abs_lt.mp hx
  have h1 : 0 < 1 - (x - 1) := by linarith
  have h2 : 0 < 1 + (x - 1) := by linarith
  show ((1 : ℝ) - 1) ^ 2 - (1 - 1) ^ 4 ≤ (x - 1) ^ 2 - (x - 1) ^ 4
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) (mul_pos h1 h2).le]

lemma toyWall_nonneg (t : ℝ) : 0 ≤ 1 - (1 + t ^ 2)⁻¹ := by
  have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have : (1 + t ^ 2)⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, div_le_one hp]
    nlinarith [sq_nonneg t]
  linarith

lemma toyWall_lt (t : ℝ) : 1 - (1 + t ^ 2)⁻¹ < 1 := by
  have hp : (0 : ℝ) < (1 + t ^ 2)⁻¹ := by positivity
  linarith

lemma toyWall_tendsto :
    Filter.Tendsto (fun t : ℝ => 1 - (1 + t ^ 2)⁻¹) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun t : ℝ => 1 + t ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono
      (fun t => show t ≤ 1 + t ^ 2 by nlinarith [sq_nonneg (2 * t - 1)])
      Filter.tendsto_id
  have h2 := tendsto_inv_atTop_zero.comp h
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  simpa [Function.comp] using h3

lemma toyPot_unstable :
    (∀ φ : ℝ, (fun φ : ℝ => (φ - 1) ^ 2 - (φ - 1) ^ 4) 1 ≤
      (fun φ : ℝ => (φ - 1) ^ 2 - (φ - 1) ^ 4) φ) → False := by
  intro h
  have := h 3
  norm_num at this

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    1 / ((10 : ℝ) ^ 139) ^ 4, by positivity,
    fun h => (toyPot_unstable h).elim,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  refine ⟨⟨3, by norm_num⟩, by positivity, toyWall_tendsto, (10 : ℝ) ^ 139,
    by positivity, ?_, by norm_num, by norm_num⟩
  rw [one_div_mul_cancel]
  positivity

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun t => 1 - (1 + t ^ 2)⁻¹, toyWall_nonneg, toyWall_lt⟩, ?_⟩
  rintro ⟨_, hΓ, _⟩
  exact lt_irrefl _ hΓ

-- @@ Stmt
/-- Distance (light-years) covered by the bubble wall after `n` years, from its speed sampled yearly. -/
def radius (w : World) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, w.wallSpeed k

def Result (w : World) : Prop :=
  (∀ ε > 0, ∃ D : ℝ, ∀ d ≥ D, ∃ n : ℕ, (n : ℝ) ≤ (1 + ε) * d ∧ d ≤ radius w n) ∧
  (∀ d > 0, ∀ n : ℕ, d ≤ radius w n → d < n)

-- @@ Proof
lemma radius_lt (w : World) {n : ℕ} (hn : 0 < n) : radius w n < n := by
  unfold radius
  have : ∑ k ∈ Finset.range n, w.wallSpeed k < ∑ k ∈ Finset.range n, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (fun k _ => w.wall_subluminal k)
  simpa using this

lemma radius_cesaro (w : World) (h : Filter.Tendsto w.wallSpeed Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ * radius w n) Filter.atTop (nhds 1) := by
  have := (h.comp tendsto_natCast_atTop_atTop).cesaro
  exact this

lemma causal_part (w : World) : ∀ d > 0, ∀ n : ℕ, d ≤ radius w n → d < n := by
  intro d hd n hdn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : radius w 0 = 0 := by simp [radius]
    rw [h0] at hdn
    rw [Nat.cast_zero]
    linarith
  · exact lt_of_le_of_lt hdn (radius_lt w hn)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  refine ⟨?_, causal_part w⟩
  intro ε hε
  obtain ⟨_, _, hwall, _⟩ := hH
  have hc := radius_cesaro w hwall
  set a : ℝ := (2 + ε) / (2 * (1 + ε)) with ha_def
  have ha1 : a < 1 := by
    rw [ha_def, div_lt_one (by positivity)]
    linarith
  have ha0 : 0 < a := by rw [ha_def]; positivity
  have ha_eq : a * (1 + ε) = 1 + ε / 2 := by
    rw [ha_def, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  have hev := (tendsto_order.1 hc).1 a ha1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (2 / ε) ((N : ℝ) + 2), fun d hd => ?_⟩
  have hd1 : 2 / ε ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : (N : ℝ) + 2 ≤ d := le_trans (le_max_right _ _) hd
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd0 : 0 ≤ d := by linarith
  have hdd : d ≤ (1 + ε) * d := by nlinarith
  have hεd : 2 ≤ d * ε := (div_le_iff₀ hε).1 hd1
  have hdpos : 0 ≤ (1 + ε) * d := by linarith
  have hfl : ((⌊(1 + ε) * d⌋₊ : ℕ) : ℝ) ≤ (1 + ε) * d := Nat.floor_le hdpos
  have hfl2 : (1 + ε) * d < ((⌊(1 + ε) * d⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnN : N ≤ ⌊(1 + ε) * d⌋₊ := by
    have : (N : ℝ) < ((⌊(1 + ε) * d⌋₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast this.le
  have hnpos : (0 : ℝ) < ((⌊(1 + ε) * d⌋₊ : ℕ) : ℝ) := by linarith
  have key := hN _ hnN
  have hr : a * ((⌊(1 + ε) * d⌋₊ : ℕ) : ℝ) < radius w ⌊(1 + ε) * d⌋₊ := by
    have := mul_lt_mul_of_pos_left key hnpos
    rw [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul] at this
    linarith
  refine ⟨⌊(1 + ε) * d⌋₊, hfl, ?_⟩
  have hlow : a * ((1 + ε) * d - 1) ≤ a * ((⌊(1 + ε) * d⌋₊ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have hexp : a * ((1 + ε) * d - 1) = (1 + ε / 2) * d - a := by
    rw [mul_sub, ← mul_assoc, ha_eq, mul_one]
  nlinarith

def deadWorld : World :=
  ⟨fun φ => (φ - 1) ^ 2 - (φ - 1) ^ 4, 1, one_pos, toyPot_localMin,
    0, le_refl 0, fun _ => rfl,
    fun _ => 0, fun _ => le_refl 0, fun _ => zero_lt_one⟩

lemma deadWorld_radius (m : ℕ) : radius deadWorld m = 0 :=
  Finset.sum_eq_zero (fun _ _ => rfl)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨deadWorld, fun h => ?_⟩
  obtain ⟨D, hD⟩ := h.1 1 one_pos
  obtain ⟨n, _, hn⟩ := hD (max D 1) (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ max D 1 := le_max_right _ _
  rw [deadWorld_radius n] at hn
  linarith
