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
/-- Present total interior volume, per unit ordinary volume, of the
white-hole remnants that formed from evaporated holes and still exist. -/
def World.remVolDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

/-- Each end-state object of an evaporated hole outlives the black-hole phase
by more than a factor 40, and the surviving remnants carry an interior volume
density of at least 10^21 l_P^3 ρ_DM / m_P. -/
def Result (w : World) : Prop :=
  (∀ i, i < w.n → w.evaporated i → 40 * w.evapTime i < w.remLife i) ∧
  10 ^ 21 * w.lP ^ 3 * w.rhoDM / w.mP ≤ w.remVolDens

-- @@ Proof
lemma ratio_ge (w : World) (i : ℕ) : (10:ℝ) ^ 6 ≤ w.m0 i / w.mP := by
  rw [le_div_iff₀ w.mP_pos]
  exact w.macroscopic i

lemma pow4_ge (x : ℝ) (hx : (10:ℝ) ^ 6 ≤ x) : (10:ℝ) ^ 24 ≤ x ^ 4 := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have h2 := mul_le_mul hx hx (by norm_num) hx0
  have h4 := mul_le_mul h2 h2 (by norm_num) (mul_nonneg hx0 hx0)
  have e : x ^ 4 = (x * x) * (x * x) := by ring
  rw [e]
  linarith [h4]

theorem life_bound (w : World) (h : Hypothesis w) (i : ℕ) (hi : i < w.n)
    (he : w.evaporated i) : 40 * w.evapTime i < w.remLife i := by
  obtain ⟨_, _, _, hl, _⟩ := h.1 i hi he
  have hx := ratio_ge w i
  have hx0 : 0 < w.m0 i / w.mP := lt_of_lt_of_le (by norm_num) hx
  have ha : 0 < w.tP * (w.m0 i / w.mP) ^ 3 := mul_pos w.tP_pos (pow_pos hx0 3)
  have hk : 40 * 5120 * Real.pi < w.m0 i / w.mP := by
    have := Real.pi_le_four
    linarith
  have hm := mul_lt_mul_of_pos_right hk ha
  have e1 : 40 * w.evapTime i
      = 40 * 5120 * Real.pi * (w.tP * (w.m0 i / w.mP) ^ 3) := by
    unfold World.evapTime; ring
  have e2 : w.tP * (w.m0 i / w.mP) ^ 4
      = (w.m0 i / w.mP) * (w.tP * (w.m0 i / w.mP) ^ 3) := by ring
  rw [e1]
  linarith

theorem vol_bound (w : World) (h : Hypothesis w) :
    10 ^ 23 * w.lP ^ 3 / w.mP * w.rhoRem ≤ w.remVolDens := by
  unfold World.rhoRem World.remVolDens
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  split_ifs with hc
  · obtain ⟨_, _, hM, _, _, hV, _⟩ := h.1 i hi hc.1
    have hl3 : 0 ≤ w.lP ^ 3 := pow_nonneg w.lP_pos.le 3
    have hnd := w.numDens_nonneg i
    have key : 10 ^ 23 * w.lP ^ 3 * (w.numDens i * w.remMass i)
        ≤ 10 ^ 24 * w.lP ^ 3 * w.numDens i * w.mP := by
      nlinarith [mul_nonneg (mul_nonneg hl3 hnd) (sub_nonneg.2 hM)]
    have h1 : 10 ^ 23 * w.lP ^ 3 / w.mP * (w.numDens i * w.remMass i)
        ≤ 10 ^ 24 * w.lP ^ 3 * w.numDens i := by
      rw [div_mul_eq_mul_div, div_le_iff₀ w.mP_pos]
      linarith [key]
    have hx4 := pow4_ge (w.m0 i / w.mP) (ratio_ge w i)
    have hv : 10 ^ 24 * w.lP ^ 3 ≤ w.remVol i :=
      le_trans (mul_le_mul_of_nonneg_right hx4 hl3) hV
    have h2 := mul_le_mul_of_nonneg_left hv hnd
    linarith
  · simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  refine ⟨fun i hi he => life_bound w h i hi he, ?_⟩
  have hv := vol_bound w h
  have hr := h.2.1
  have hc : 0 ≤ 10 ^ 23 * w.lP ^ 3 / w.mP :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg w.lP_pos.le 3)) w.mP_pos.le
  have hm := mul_le_mul_of_nonneg_left hr hc
  calc 10 ^ 21 * w.lP ^ 3 * w.rhoDM / w.mP
      = 10 ^ 23 * w.lP ^ 3 / w.mP * (w.rhoDM / 100) := by ring
    _ ≤ 10 ^ 23 * w.lP ^ 3 / w.mP * w.rhoRem := hm
    _ ≤ w.remVolDens := hv

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hE : wNo.evaporated 0 := by
    simp only [World.evaporated, World.evapTime, wNo]
    norm_num
    nlinarith
  have h1 := h.1 0 (by norm_num [wNo]) hE
  have hz : wNo.remLife 0 = 0 := rfl
  have hp : 0 < wNo.evapTime 0 := by
    simp only [World.evapTime, wNo]
    positivity
  linarith
