-- @@ Hyp
/-- Possible end states of an evaporating black hole. -/
inductive EndState
  | noRemnant
  | whiteHole
  | other
  deriving DecidableEq

/-- A cosmological world with a population of primordial black-hole species.
It contains Planck units, the present cosmic time, the observed dark-matter
density split against non-remnant dark components, and for each species its
initial mass, present number density, end state and end-state properties.
Species are indexed by `i < n`. The modelling assumption `macroscopic` says
that primordial holes start out semiclassical, far above the Planck mass
(at least 10^6 Planck masses). Hawking evaporation follows the standard law
t_evap = 5120 π t_P (m/m_P)^3. Nothing here says what an evaporated hole
becomes. That is the hypothesis. -/
structure World : Type where
  /-- Planck mass, time and length. -/
  mP : ℝ
  tP : ℝ
  lP : ℝ
  mP_pos : 0 < mP
  tP_pos : 0 < tP
  lP_pos : 0 < lP
  /-- Present age of the universe. -/
  tUniv : ℝ
  tUniv_pos : 0 < tUniv
  /-- Observed present-day dark-matter mass density. -/
  rhoDM : ℝ
  rhoDM_pos : 0 < rhoDM
  /-- Present density of all dark-matter components other than remnants. -/
  rhoOther : ℝ
  rhoOther_nonneg : 0 ≤ rhoOther
  /-- Number of primordial black-hole species (indices `0, …, n-1`). -/
  n : ℕ
  /-- Initial (formation) mass of each species. -/
  m0 : ℕ → ℝ
  /-- Primordial holes are macroscopic, semiclassical objects. -/
  macroscopic : ∀ i, 10 ^ 6 * mP ≤ m0 i
  /-- Present-day number density of each species. Holes and their end-state
  objects are in one-to-one correspondence, so this is measured today and
  already includes cosmological dilution. -/
  numDens : ℕ → ℝ
  numDens_nonneg : ∀ i, 0 ≤ numDens i
  /-- What each species becomes at the end of Hawking evaporation. -/
  fate : ℕ → EndState
  /-- Mass, lifetime (counted from the end of evaporation), interior volume,
  and non-gravitational interaction cross-section of the end-state object. -/
  remMass : ℕ → ℝ
  remMass_nonneg : ∀ i, 0 ≤ remMass i
  remLife : ℕ → ℝ
  remVol : ℕ → ℝ
  remCross : ℕ → ℝ
  remCross_nonneg : ∀ i, 0 ≤ remCross i

/-- Hawking evaporation time of species `i`: 5120 π t_P (m0/m_P)^3. -/
def World.evapTime (w : World) (i : ℕ) : ℝ :=
  5120 * Real.pi * w.tP * (w.m0 i / w.mP) ^ 3

/-- Species `i` has already finished evaporating by today. -/
def World.evaporated (w : World) (i : ℕ) : Prop :=
  w.evapTime i < w.tUniv

open Classical in
/-- Present mass density in white-hole remnants that formed from evaporated
holes and still exist today. -/
def World.rhoRem (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remMass i else 0

/-- Rovelli–Vidotto (2018). Every black hole that has finished Hawking
evaporating tunnels into a white hole with these properties:
* it has Planck-scale mass (between m_P and 10 m_P), so almost all of the
  macroscopic initial mass was radiated away;
* it is long-lived, with lifetime at least t_P (m0/m_P)^4 (the
  Rovelli–Vidotto scaling), and it survives until today;
* it has a huge interior volume, at least (m0/m_P)^4 Planck volumes, which is
  at least 10^24 l_P^3 because the hole is macroscopic;
* it interacts only gravitationally, with zero non-gravitational
  cross-section, so it is dark.

These remnants make up some or all of the dark matter. The observed
dark-matter density is exactly remnants plus the other components, and the
remnants are a non-negligible part of it (at least 1%). "All" is the case
`rhoOther = 0`. -/
def Hypothesis (w : World) : Prop :=
  (∀ i, i < w.n → w.evaporated i →
      w.fate i = EndState.whiteHole ∧
      w.mP ≤ w.remMass i ∧ w.remMass i ≤ 10 * w.mP ∧
      w.tP * (w.m0 i / w.mP) ^ 4 ≤ w.remLife i ∧
      w.tUniv < w.evapTime i + w.remLife i ∧
      (w.m0 i / w.mP) ^ 4 * w.lP ^ 3 ≤ w.remVol i ∧
      w.remCross i = 0) ∧
  w.rhoDM / 100 ≤ w.rhoRem ∧
  w.rhoDM = w.rhoRem + w.rhoOther

/-- A world where 10^6-Planck-mass primordial holes evaporated and left dark
white-hole remnants that make up all the dark matter. -/
def wYes : World :=
  { mP := 1, tP := 1, lP := 1,
    mP_pos := one_pos, tP_pos := one_pos, lP_pos := one_pos,
    tUniv := 10 ^ 23, tUniv_pos := by norm_num,
    rhoDM := 1, rhoDM_pos := one_pos,
    rhoOther := 0, rhoOther_nonneg := le_refl 0,
    n := 1,
    m0 := fun _ => 10 ^ 6, macroscopic := fun _ => by norm_num,
    numDens := fun _ => 1, numDens_nonneg := fun _ => zero_le_one,
    fate := fun _ => EndState.whiteHole,
    remMass := fun _ => 1, remMass_nonneg := fun _ => zero_le_one,
    remLife := fun _ => 10 ^ 25,
    remVol := fun _ => 10 ^ 24,
    remCross := fun _ => 0, remCross_nonneg := fun _ => le_refl 0 }

/-- The same population, except that the evaporated holes leave no remnant. -/
def wNo : World :=
  { mP := 1, tP := 1, lP := 1,
    mP_pos := one_pos, tP_pos := one_pos, lP_pos := one_pos,
    tUniv := 10 ^ 23, tUniv_pos := by norm_num,
    rhoDM := 1, rhoDM_pos := one_pos,
    rhoOther := 1, rhoOther_nonneg := zero_le_one,
    n := 1,
    m0 := fun _ => 10 ^ 6, macroscopic := fun _ => by norm_num,
    numDens := fun _ => 1, numDens_nonneg := fun _ => zero_le_one,
    fate := fun _ => EndState.noRemnant,
    remMass := fun _ => 0, remMass_nonneg := fun _ => le_refl 0,
    remLife := fun _ => 0,
    remVol := fun _ => 0,
    remCross := fun _ => 0, remCross_nonneg := fun _ => le_refl 0 }

theorem sat : ∃ w, Hypothesis w := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hE : ∀ i, wYes.evapTime i < wYes.tUniv := by
    intro i
    simp only [World.evapTime, wYes]
    norm_num
    nlinarith
  have hL : ∀ i, wYes.tUniv < wYes.evapTime i + wYes.remLife i := by
    intro i
    simp only [World.evapTime, wYes]
    norm_num
    nlinarith
  have hR : wYes.rhoRem = 1 := by
    have hc : wYes.evaporated 0 ∧ wYes.fate 0 = EndState.whiteHole ∧
        wYes.tUniv < wYes.evapTime 0 + wYes.remLife 0 := ⟨hE 0, rfl, hL 0⟩
    unfold World.rhoRem
    rw [show wYes.n = 1 from rfl, Finset.sum_range_one, if_pos hc]
    simp [wYes]
  refine ⟨wYes, ?_, ?_, ?_⟩
  · intro i _ _
    refine ⟨rfl, ?_, ?_, ?_, hL i, ?_, rfl⟩ <;> norm_num [wYes]
  · rw [hR]; norm_num [wYes]
  · rw [hR]; norm_num [wYes]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨wNo, fun h => ?_⟩
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hE : wNo.evaporated 0 := by
    simp only [World.evaporated, World.evapTime, wNo]
    norm_num
    nlinarith
  have hf := (h.1 0 (by norm_num [wNo]) hE).1
  simp [wNo] at hf

-- @@ Stmt
open Classical in
/-- Present spatial density of interior volume hidden inside end-state objects
of evaporated holes that are non-interacting (zero non-gravitational
cross-section) and still exist today. -/
def hiddenVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.remCross i = 0 ∧ w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

/-- Every Planck mass of dark matter hides at least 10^21 Planck volumes of
interior space. -/
def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * hiddenVol w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hl3 : (0:ℝ) < w.lP ^ 3 := pow_pos w.lP_pos 3
  have hc3 : (0:ℝ) ≤ 10 ^ 23 * w.lP ^ 3 :=
    mul_nonneg (by norm_num) hl3.le
  have key : 10 ^ 23 * w.lP ^ 3 * w.rhoRem ≤ w.mP * hiddenVol w := by
    unfold World.rhoRem hiddenVol
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < w.n := Finset.mem_range.mp hi
    have hN := w.numDens_nonneg i
    have hr : (10:ℝ) ^ 6 ≤ w.m0 i / w.mP := by
      rw [le_div_iff₀ w.mP_pos]; exact w.macroscopic i
    have hr4 : ((10:ℝ) ^ 6) ^ 4 ≤ (w.m0 i / w.mP) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hr 4
    by_cases hc : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    · obtain ⟨_, _, hm2, _, hs, hv, hx⟩ := h.1 i hi' hc.1
      rw [if_pos hc, if_pos ⟨hc.1, hx, hs⟩]
      have hvol : (10:ℝ) ^ 24 * w.lP ^ 3 ≤ w.remVol i := by
        have e : ((10:ℝ) ^ 6) ^ 4 = 10 ^ 24 := by norm_num
        rw [e] at hr4
        have := mul_le_mul_of_nonneg_right hr4 hl3.le
        linarith
      have h1 : w.numDens i * w.remMass i ≤ w.numDens i * (10 * w.mP) :=
        mul_le_mul_of_nonneg_left hm2 hN
      have h2 : w.numDens i * (10 ^ 24 * w.lP ^ 3) ≤ w.numDens i * w.remVol i :=
        mul_le_mul_of_nonneg_left hvol hN
      calc 10 ^ 23 * w.lP ^ 3 * (w.numDens i * w.remMass i)
          ≤ 10 ^ 23 * w.lP ^ 3 * (w.numDens i * (10 * w.mP)) :=
            mul_le_mul_of_nonneg_left h1 hc3
        _ = w.mP * (w.numDens i * (10 ^ 24 * w.lP ^ 3)) := by ring
        _ ≤ w.mP * (w.numDens i * w.remVol i) :=
            mul_le_mul_of_nonneg_left h2 w.mP_pos.le
    · rw [if_neg hc, mul_zero]
      split_ifs with hc2
      · obtain ⟨_, _, _, _, _, hv, _⟩ := h.1 i hi' hc2.1
        have h4 : (0:ℝ) ≤ (w.m0 i / w.mP) ^ 4 :=
          le_trans (by norm_num) hr4
        have hq : (0:ℝ) ≤ (w.m0 i / w.mP) ^ 4 * w.lP ^ 3 :=
          mul_nonneg h4 hl3.le
        exact mul_nonneg w.mP_pos.le (mul_nonneg hN (le_trans hq hv))
      · simp
  have h1 := h.2.1
  have h2 : 10 ^ 23 * w.lP ^ 3 * (w.rhoDM / 100) ≤ 10 ^ 23 * w.lP ^ 3 * w.rhoRem :=
    mul_le_mul_of_nonneg_left h1 hc3
  unfold Result
  calc 10 ^ 21 * w.lP ^ 3 * w.rhoDM = 10 ^ 23 * w.lP ^ 3 * (w.rhoDM / 100) := by ring
    _ ≤ 10 ^ 23 * w.lP ^ 3 * w.rhoRem := h2
    _ ≤ w.mP * hiddenVol w := key

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, ?_⟩
  have h0 : hiddenVol wNo = 0 := by
    unfold hiddenVol
    apply Finset.sum_eq_zero
    intro i _
    split_ifs <;> simp [wNo]
  unfold Result
  rw [h0]
  norm_num [wNo]
