-- @@ Hyp
/-- A toy particle-physics world. It has finitely many particle species, each with a mass
(MeV), an electric charge and a baryon number. Each decay channel `a → F` has a decay
rate. The modelling assumptions are: rates are nonnegative, the set of channels is
finite, decays have at least two bodies, decays conserve charge, and decays are
kinematically allowed. Baryon-number conservation is deliberately NOT assumed. Whether the
proton decays at all is also left open. -/
structure World : Type where
  n : ℕ
  mass : Fin n → ℝ
  charge : Fin n → ℤ
  baryon : Fin n → ℚ
  proton : Fin n
  proton_mass : mass proton = 938.272
  proton_charge : charge proton = 1
  proton_baryon : baryon proton = 1
  mass_nonneg : ∀ a, 0 ≤ mass a
  channels : Finset (Multiset (Fin n))
  rate : Fin n → Multiset (Fin n) → ℝ
  rate_nonneg : ∀ a F, 0 ≤ rate a F
  rate_supp : ∀ a F, F ∉ channels → rate a F = 0
  two_body : ∀ a F, 0 < rate a F → 2 ≤ Multiset.card F
  charge_cons : ∀ a F, 0 < rate a F → (F.map charge).sum = charge a
  kinematic : ∀ a F, 0 < rate a F → (F.map mass).sum < mass a

/-- Total decay width of species `a`. -/
def width (w : World) (a : Fin w.n) : ℝ := ∑ F ∈ w.channels, w.rate a F

/-- Probability that a particle of species `a` has not yet decayed at time `t`. -/
def survival (w : World) (a : Fin w.n) (t : ℝ) : ℝ := Real.exp (-(width w a * t))

/-- Proton decay. Every proton eventually decays: its survival probability tends to 0.
Baryon number is violated: some open proton decay channel changes the total baryon number. -/
def Hypothesis (w : World) : Prop :=
  Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0) ∧
  ∃ F ∈ w.channels, 0 < w.rate w.proton F ∧ (F.map w.baryon).sum ≠ w.baryon w.proton

/-- Species: 0 = proton, 1 = positron, 2 = neutral pion. -/
def exMass : Fin 3 → ℝ := ![938.272, 0.511, 134.977]
def exCharge : Fin 3 → ℤ := ![1, 1, 0]
def exBaryon : Fin 3 → ℚ := ![1, 0, 0]
def exChan : Multiset (Fin 3) := {1, 2}

def exRate (r : ℝ) (a : Fin 3) (F : Multiset (Fin 3)) : ℝ :=
  if a = 0 ∧ F = exChan then r else 0

def exWorld (r : ℝ) (hr : 0 ≤ r) : World where
  n := 3
  mass := exMass
  charge := exCharge
  baryon := exBaryon
  proton := 0
  proton_mass := by simp [exMass]
  proton_charge := by simp [exCharge]
  proton_baryon := by simp [exBaryon]
  mass_nonneg := by
    intro a
    fin_cases a <;> norm_num [exMass]
  channels := {exChan}
  rate := exRate r
  rate_nonneg := by
    intro a F
    unfold exRate
    split_ifs <;> linarith
  rate_supp := by
    intro a F hF
    unfold exRate
    rw [if_neg]
    rintro ⟨_, rfl⟩
    exact hF (Finset.mem_singleton_self _)
  two_body := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · rw [hc.2]
      simp [exChan]
    · exact absurd h (lt_irrefl _)
  charge_cons := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [exChan, exCharge]
    · exact absurd h (lt_irrefl _)
  kinematic := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      norm_num [exChan, exMass]
    · exact absurd h (lt_irrefl _)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨exWorld 1 zero_le_one, ?_, exChan, Finset.mem_singleton_self _, ?_, ?_⟩
  · have hw : width (exWorld 1 zero_le_one) (exWorld 1 zero_le_one).proton = 1 := by
      simp [width, exWorld, exRate]
    unfold survival
    rw [hw]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero
  · simp [exWorld, exRate]
  · simp [exWorld, exChan, exBaryon]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨exWorld 0 le_rfl, ?_⟩
  rintro ⟨_, F, _, hF, _⟩
  simp [exWorld, exRate] at hF

-- @@ Stmt
/-- Baryon number carried by a collection of particles, as a real number. -/
def baryonOf (w : World) (F : Multiset (Fin w.n)) : ℝ :=
  (((F.map w.baryon).sum : ℚ) : ℝ)

/-- Branching ratio of the proton into the products `F`. -/
def branching (w : World) (F : Multiset (Fin w.n)) : ℝ :=
  w.rate w.proton F / width w w.proton

/-- Probability that a proton has decayed into `F` by time `t`. -/
def decayProb (w : World) (t : ℝ) (F : Multiset (Fin w.n)) : ℝ :=
  (1 - survival w w.proton t) * branching w F

/-- Average of `f (baryon number)` for one initial proton at time `t`: either it survives,
with baryon number 1, or it has been replaced by the products of one of its channels. -/
def avg (w : World) (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  survival w w.proton t * f 1 +
    ∑ F ∈ w.channels, decayProb w t F * f (baryonOf w F)

/-- Average of `f (total baryon number)` for a lump of `N` initial protons that decay
independently, obtained by averaging over the protons one at a time. -/
def lumpAvg (w : World) (t : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | N + 1, f => avg w t (fun x => lumpAvg w t N (fun b => f (b + x)))

/-- At every positive time, every prediction `c` of the baryon number of a lump of `N`
protons has a mean-square error of at least `κ N s (1 - s)`, where `s < 1` is the
one-proton survival probability and `κ > 0` does not depend on the time, `N` or `c`. -/
def Result (w : World) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 < t →
    survival w w.proton t < 1 ∧
    ∀ (N : ℕ) (c : ℝ),
      κ * (N : ℝ) * (survival w w.proton t * (1 - survival w w.proton t))
        ≤ lumpAvg w t N (fun b => (b - c) ^ 2)

-- @@ Proof
/-- Mean baryon number of one initial proton. -/
def mean (w : World) (t : ℝ) : ℝ := avg w t (fun x => x)

/-- Variance of the baryon number of one initial proton. -/
def vari (w : World) (t : ℝ) : ℝ := avg w t (fun x => x ^ 2) - (mean w t) ^ 2

/-- Mean square baryon change in a proton decay. -/
def kick (w : World) : ℝ :=
  ∑ F ∈ w.channels, branching w F * (baryonOf w F - 1) ^ 2

/-- Mean baryon change in a proton decay. -/
def drift (w : World) : ℝ :=
  ∑ F ∈ w.channels, branching w F * (baryonOf w F - 1)

lemma sum_quad {ι : Type} (S : Finset ι) (P y : ι → ℝ) (A c : ℝ) :
    ∑ i ∈ S, P i * (A + (y i - c) ^ 2)
      = (A + c ^ 2) * ∑ i ∈ S, P i - 2 * c * ∑ i ∈ S, P i * y i
        + ∑ i ∈ S, P i * (y i) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma width_pos (w : World) {F : Multiset (Fin w.n)} (hF : F ∈ w.channels)
    (h : 0 < w.rate w.proton F) : 0 < width w w.proton := by
  have h1 : w.rate w.proton F ≤ ∑ G ∈ w.channels, w.rate w.proton G :=
    Finset.single_le_sum (f := fun G => w.rate w.proton G)
      (fun G _ => w.rate_nonneg w.proton G) hF
  unfold width
  exact lt_of_lt_of_le h h1

lemma surv_lt (w : World) (hG : 0 < width w w.proton) {t : ℝ} (ht : 0 < t) :
    survival w w.proton t < 1 := by
  have hneg : -(width w w.proton * t) < 0 := by
    have hp : 0 < width w w.proton * t := mul_pos hG ht
    linarith
  have h : Real.exp (-(width w w.proton * t)) < Real.exp 0 :=
    Real.exp_strictMono hneg
  rw [Real.exp_zero] at h
  unfold survival
  exact h

lemma branching_nonneg (w : World) (hG : 0 < width w w.proton)
    (F : Multiset (Fin w.n)) : 0 ≤ branching w F := by
  unfold branching
  exact div_nonneg (w.rate_nonneg _ _) hG.le

lemma branching_sum (w : World) (hG : 0 < width w w.proton) :
    ∑ F ∈ w.channels, branching w F = 1 := by
  unfold branching
  rw [← Finset.sum_div]
  exact div_self hG.ne'

lemma total_prob (w : World) (t : ℝ) (hG : 0 < width w w.proton) :
    survival w w.proton t + ∑ F ∈ w.channels, decayProb w t F = 1 := by
  have h : ∑ F ∈ w.channels, decayProb w t F = 1 - survival w w.proton t := by
    unfold decayProb
    rw [← Finset.mul_sum, branching_sum w hG, mul_one]
  rw [h]
  ring

lemma avg_quad (w : World) (t : ℝ)
    (hn : survival w w.proton t + ∑ F ∈ w.channels, decayProb w t F = 1) (A c : ℝ) :
    avg w t (fun x => A + (x - c) ^ 2) = A + vari w t + (mean w t - c) ^ 2 := by
  have h := sum_quad w.channels (decayProb w t) (baryonOf w) A c
  have hs : ∑ F ∈ w.channels, decayProb w t F = 1 - survival w w.proton t := by
    linarith
  simp only [vari, mean, avg]
  rw [h, hs]
  ring

lemma lump_quad (w : World) (t : ℝ)
    (hn : survival w w.proton t + ∑ F ∈ w.channels, decayProb w t F = 1) (N : ℕ) :
    ∀ c : ℝ, lumpAvg w t N (fun b => (b - c) ^ 2)
      = (N : ℝ) * vari w t + ((N : ℝ) * mean w t - c) ^ 2 := by
  induction N with
  | zero =>
    intro c
    have h : lumpAvg w t 0 (fun b => (b - c) ^ 2) = (0 - c) ^ 2 := rfl
    rw [h]
    push_cast
    ring
  | succ N ih =>
    intro c
    have h1 : lumpAvg w t (N + 1) (fun b => (b - c) ^ 2)
        = avg w t (fun x => (N : ℝ) * vari w t + (x - (c - (N : ℝ) * mean w t)) ^ 2) := by
      show avg w t (fun x => lumpAvg w t N (fun b => (b + x - c) ^ 2)) = _
      refine congrArg (avg w t) (funext fun x => ?_)
      have h2 : (fun b : ℝ => (b + x - c) ^ 2) = fun b : ℝ => (b - (c - x)) ^ 2 := by
        funext b
        ring
      show lumpAvg w t N (fun b => (b + x - c) ^ 2) = _
      rw [h2, ih]
      ring
    rw [h1, avg_quad w t hn]
    push_cast
    ring

lemma drift_sq_le (w : World) (hG : 0 < width w w.proton) :
    (drift w) ^ 2 ≤ kick w := by
  have h0 : 0 ≤ ∑ F ∈ w.channels,
      branching w F * (0 + ((baryonOf w F - 1) - drift w) ^ 2) :=
    Finset.sum_nonneg (fun F _ =>
      mul_nonneg (branching_nonneg w hG F) (add_nonneg le_rfl (sq_nonneg _)))
  have hc : ∑ F ∈ w.channels,
      branching w F * (0 + ((baryonOf w F - 1) - drift w) ^ 2)
      = (0 + (drift w) ^ 2) * ∑ F ∈ w.channels, branching w F
        - 2 * drift w * drift w + kick w :=
    sum_quad w.channels (branching w) (fun F => baryonOf w F - 1) 0 (drift w)
  rw [hc, branching_sum w hG] at h0
  nlinarith [h0]

lemma vari_lower (w : World) (t : ℝ) (hG : 0 < width w w.proton) :
    survival w w.proton t * (1 - survival w w.proton t) * kick w ≤ vari w t := by
  have hkm := drift_sq_le w hG
  have e1 : ∑ F ∈ w.channels, decayProb w t F * (0 + (baryonOf w F - 1) ^ 2)
      = (1 - survival w w.proton t) * kick w := by
    unfold decayProb kick
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    ring
  have e3 : ∑ F ∈ w.channels, decayProb w t F * baryonOf w F
      = (1 - survival w w.proton t) * (drift w + ∑ F ∈ w.channels, branching w F) := by
    unfold decayProb drift
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    ring
  have e2 : mean w t - 1 = (1 - survival w w.proton t) * drift w := by
    simp only [mean, avg]
    rw [e3, branching_sum w hG]
    ring
  have e4 : avg w t (fun x => 0 + (x - 1) ^ 2)
      = (1 - survival w w.proton t) * kick w := by
    simp only [avg]
    rw [e1]
    ring
  have e5 := avg_quad w t (total_prob w t hG) 0 1
  rw [e4, e2] at e5
  nlinarith [mul_nonneg (sq_nonneg (1 - survival w w.proton t)) (sub_nonneg.2 hkm), e5]

lemma kick_pos (w : World) (hG : 0 < width w w.proton) {F : Multiset (Fin w.n)}
    (hF : F ∈ w.channels) (hr : 0 < w.rate w.proton F)
    (hb : (F.map w.baryon).sum ≠ w.baryon w.proton) : 0 < kick w := by
  have hne : baryonOf w F - 1 ≠ 0 := by
    intro h
    apply hb
    rw [w.proton_baryon]
    have h' : (((F.map w.baryon).sum : ℚ) : ℝ) = 1 := by
      unfold baryonOf at h
      linarith
    exact_mod_cast h'
  have hsq : 0 < (baryonOf w F - 1) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have hbr : 0 < branching w F := by
    unfold branching
    exact div_pos hr hG
  unfold kick
  exact Finset.sum_pos'
    (fun G _ => mul_nonneg (branching_nonneg w hG G) (sq_nonneg _))
    ⟨F, hF, mul_pos hbr hsq⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, F, hF, hr, hb⟩
  have hG : 0 < width w w.proton := width_pos w hF hr
  refine ⟨kick w, kick_pos w hG hF hr hb, fun t ht => ⟨surv_lt w hG ht, fun N c => ?_⟩⟩
  rw [lump_quad w t (total_prob w t hG) N c]
  have hv := vari_lower w t hG
  have h1 := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))
  nlinarith [sq_nonneg ((N : ℝ) * mean w t - c), h1]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨κ, hκ, h⟩
  obtain ⟨hs, hN⟩ := h 1 one_pos
  have h1 := hN 1 1
  have hs0 : 0 < survival w w.proton 1 := by
    unfold survival
    exact Real.exp_pos _
  have hex : ∃ F ∈ w.channels, 0 < w.rate w.proton F ∧
      (F.map w.baryon).sum ≠ w.baryon w.proton := by
    by_contra hno
    have hsum : ∑ F ∈ w.channels, decayProb w 1 F * (0 + baryonOf w F - 1) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro F hF
      by_cases hr : 0 < w.rate w.proton F
      · have hb : (F.map w.baryon).sum = w.baryon w.proton := by
          by_contra hb
          exact hno ⟨F, hF, hr, hb⟩
        have hb' : baryonOf w F = 1 := by
          unfold baryonOf
          rw [hb, w.proton_baryon]
          norm_num
        rw [hb']
        ring
      · have h0 : w.rate w.proton F = 0 :=
          le_antisymm (not_lt.1 hr) (w.rate_nonneg _ _)
        unfold decayProb branching
        rw [h0]
        ring
    have hz : lumpAvg w 1 1 (fun b => (b - 1) ^ 2) = 0 := by
      show avg w 1 (fun x => (0 + x - 1) ^ 2) = 0
      simp only [avg]
      rw [hsum]
      ring
    rw [hz] at h1
    have hs1 : 0 < 1 - survival w w.proton 1 := by linarith
    have hpos : 0 < κ * ((1 : ℕ) : ℝ) *
        (survival w w.proton 1 * (1 - survival w w.proton 1)) :=
      mul_pos (mul_pos hκ (by norm_num)) (mul_pos hs0 hs1)
    exact absurd h1 (not_le.2 hpos)
  refine ⟨?_, hex⟩
  obtain ⟨F, hF, hr, _⟩ := hex
  have hG : 0 < width w w.proton := width_pos w hF hr
  have hlin : Filter.Tendsto (fun t : ℝ => width w w.proton * t)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hG Filter.tendsto_id
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun h => hw (reverse w h)⟩
