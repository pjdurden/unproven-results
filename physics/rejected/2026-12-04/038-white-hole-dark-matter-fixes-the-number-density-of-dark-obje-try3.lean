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
/-- Present number density of surviving white-hole remnants of evaporated holes. -/
def World.numRem (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i else 0

open Classical in
/-- Total interior volume of those remnants per unit ordinary volume. -/
def World.hiddenVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

open Classical in
/-- Total non-gravitational opacity (sum of n·σ) of those remnants. -/
def World.opacity (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remCross i else 0

/-- The number density of surviving remnants is pinned between ρ_DM/(1000 m_P)
and ρ_DM/m_P, their total interior volume per unit volume is at least
10^21 (ρ_DM/m_P) l_P^3, and their non-gravitational opacity is zero. -/
def Result (w : World) : Prop :=
  w.rhoDM / (1000 * w.mP) ≤ w.numRem ∧ w.numRem ≤ w.rhoDM / w.mP ∧
  10 ^ 21 * w.rhoDM * w.lP ^ 3 / w.mP ≤ w.hiddenVol ∧ w.opacity = 0

-- @@ Proof
lemma x4_ge (w : World) (i : ℕ) : (10:ℝ) ^ 24 ≤ (w.m0 i / w.mP) ^ 4 := by
  have h1 : (10:ℝ) ^ 6 ≤ w.m0 i / w.mP := by
    rw [le_div_iff₀ w.mP_pos]; exact w.macroscopic i
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10 ^ 6) h1 4
  calc (10:ℝ) ^ 24 = ((10:ℝ) ^ 6) ^ 4 := by norm_num
    _ ≤ _ := h2

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨hS, hlow, hsplit⟩ := hH
  have hmP := w.mP_pos
  have hlP3 : 0 < w.lP ^ 3 := pow_pos w.lP_pos 3
  have hUp : w.rhoRem ≤ 10 * w.mP * w.numRem := by
    unfold World.rhoRem World.numRem
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    · rw [if_pos h, if_pos h]
      obtain ⟨_, _, hm2, _, _, _, _⟩ := hS i hi' h.1
      have hn := w.numDens_nonneg i
      have := mul_le_mul_of_nonneg_left hm2 hn
      nlinarith
    · rw [if_neg h, if_neg h]; simp
  have hDown : w.mP * w.numRem ≤ w.rhoRem := by
    unfold World.rhoRem World.numRem
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    · rw [if_pos h, if_pos h]
      obtain ⟨_, hm1, _, _, _, _, _⟩ := hS i hi' h.1
      have hn := w.numDens_nonneg i
      have := mul_le_mul_of_nonneg_left hm1 hn
      nlinarith
    · rw [if_neg h, if_neg h]; simp
  have hVol : 10 ^ 24 * w.lP ^ 3 * w.numRem ≤ w.hiddenVol := by
    unfold World.hiddenVol World.numRem
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    · rw [if_pos h, if_pos h]
      obtain ⟨_, _, _, _, _, hv, _⟩ := hS i hi' h.1
      have hn := w.numDens_nonneg i
      have hx := x4_ge w i
      have h1 := mul_le_mul_of_nonneg_right hx hlP3.le
      have h2 : (10:ℝ) ^ 24 * w.lP ^ 3 ≤ w.remVol i := le_trans h1 hv
      have := mul_le_mul_of_nonneg_left h2 hn
      nlinarith
    · rw [if_neg h, if_neg h]; simp
  have hOp : w.opacity = 0 := by
    unfold World.opacity
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    · rw [if_pos h]
      obtain ⟨_, _, _, _, _, _, hc⟩ := hS i hi' h.1
      rw [hc, mul_zero]
    · rw [if_neg h]
  have hA : w.rhoDM ≤ 1000 * w.mP * w.numRem := by nlinarith
  refine ⟨?_, ?_, ?_, hOp⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hmP]
    nlinarith [w.rhoOther_nonneg]
  · rw [div_le_iff₀ hmP]
    have hpos : (0:ℝ) ≤ 10 ^ 21 * w.lP ^ 3 := by positivity
    have e1 := mul_le_mul_of_nonneg_left hA hpos
    have e2 := mul_le_mul_of_nonneg_right hVol hmP.le
    nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  have hc : ¬ (wNo.evaporated 0 ∧ wNo.fate 0 = EndState.whiteHole ∧
      wNo.tUniv < wNo.evapTime 0 + wNo.remLife 0) := by
    rintro ⟨_, hf, _⟩
    simp [wNo] at hf
  have h0 : wNo.numRem = 0 := by
    unfold World.numRem
    rw [show wNo.n = 1 from rfl, Finset.sum_range_one, if_neg hc]
  have h1 := h.1
  rw [h0] at h1
  norm_num [wNo] at h1
