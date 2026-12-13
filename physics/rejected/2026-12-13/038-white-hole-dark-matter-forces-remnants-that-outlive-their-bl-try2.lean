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
/-- White-hole dark matter forces (1) some species has already evaporated into a
white hole, and (2) for every evaporated species the remnant outlives the
black-hole phase by the factor m0/(5120 π m_P), hence by more than 48, carries at
least 10^23 Planck volumes per Planck mass, and keeps at most 10^-5 of the
initial mass. -/
def Result (w : World) : Prop :=
  (∃ i, i < w.n ∧ w.evaporated i ∧ w.fate i = EndState.whiteHole) ∧
  ∀ i, i < w.n → w.evaporated i →
    w.m0 i * w.evapTime i ≤ 5120 * Real.pi * w.mP * w.remLife i ∧
    48 * w.evapTime i < w.remLife i ∧
    10 ^ 23 * w.lP ^ 3 * w.remMass i ≤ w.mP * w.remVol i ∧
    10 ^ 5 * w.remMass i ≤ w.m0 i

-- @@ Proof
theorem exists_white_hole (w : World) (h : Hypothesis w) :
    ∃ i, i < w.n ∧ w.evaporated i ∧ w.fate i = EndState.whiteHole := by
  by_contra hne
  push_neg at hne
  have h0 : w.rhoRem = 0 := by
    unfold World.rhoRem
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    rintro ⟨he, hf, -⟩
    exact hne i (Finset.mem_range.mp hi) he hf
  have hpos := w.rhoDM_pos
  have h2 := h.2.1
  rw [h0] at h2
  linarith

theorem species_bounds (w : World) (h : Hypothesis w) (i : ℕ) (hi : i < w.n)
    (he : w.evaporated i) :
    w.m0 i * w.evapTime i ≤ 5120 * Real.pi * w.mP * w.remLife i ∧
    48 * w.evapTime i < w.remLife i ∧
    10 ^ 23 * w.lP ^ 3 * w.remMass i ≤ w.mP * w.remVol i ∧
    10 ^ 5 * w.remMass i ≤ w.m0 i := by
  obtain ⟨-, -, hMhi, hL, -, hV, -⟩ := h.1 i hi he
  have hmP := w.mP_pos
  have htP := w.tP_pos
  have hlP := w.lP_pos
  have hne : w.mP ≠ 0 := hmP.ne'
  obtain ⟨x, hx⟩ : ∃ x, w.m0 i = x * w.mP :=
    ⟨w.m0 i / w.mP, (div_mul_cancel₀ (w.m0 i) hne).symm⟩
  have hxd : w.m0 i / w.mP = x := by rw [hx, mul_div_cancel_right₀ x hne]
  have hE : w.evapTime i = 5120 * Real.pi * w.tP * x ^ 3 := by
    unfold World.evapTime
    rw [hxd]
  rw [hxd] at hL hV
  have hm := w.macroscopic i
  have hm' := hm
  rw [hx] at hm'
  have hx6 : (10:ℝ) ^ 6 ≤ x := le_of_mul_le_mul_right hm' hmP
  have hx6' : (1000000:ℝ) ≤ x := by norm_num at hx6; linarith
  have hx0 : 0 < x := by linarith
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hE, hx]
    calc x * w.mP * (5120 * Real.pi * w.tP * x ^ 3)
        = 5120 * Real.pi * w.mP * (w.tP * x ^ 4) := by ring
      _ ≤ 5120 * Real.pi * w.mP * w.remLife i :=
          mul_le_mul_of_nonneg_left hL (by positivity)
  · rw [hE]
    have h1 : 48 * 5120 * Real.pi < x := by linarith
    have hpos : 0 < w.tP * x ^ 3 := by positivity
    calc 48 * (5120 * Real.pi * w.tP * x ^ 3)
        = (48 * 5120 * Real.pi) * (w.tP * x ^ 3) := by ring
      _ < x * (w.tP * x ^ 3) := mul_lt_mul_of_pos_right h1 hpos
      _ = w.tP * x ^ 4 := by ring
      _ ≤ w.remLife i := hL
  · have hx4 : (10:ℝ) ^ 24 ≤ x ^ 4 := by
      calc (10:ℝ) ^ 24 = ((10:ℝ) ^ 6) ^ 4 := by norm_num
        _ ≤ x ^ 4 := by gcongr
    have hl3 : 0 < w.lP ^ 3 := by positivity
    have h1 : 10 ^ 23 * w.lP ^ 3 * w.remMass i ≤ 10 ^ 23 * w.lP ^ 3 * (10 * w.mP) :=
      mul_le_mul_of_nonneg_left hMhi (by positivity)
    have h2 : w.mP * ((10:ℝ) ^ 24 * w.lP ^ 3) ≤ w.mP * (x ^ 4 * w.lP ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx4 hl3.le) hmP.le
    have h3 : w.mP * (x ^ 4 * w.lP ^ 3) ≤ w.mP * w.remVol i :=
      mul_le_mul_of_nonneg_left hV hmP.le
    nlinarith [h1, h2, h3]
  · nlinarith [hm, hMhi]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  exact ⟨exists_white_hole w h, fun i hi he => species_bounds w h i hi he⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  obtain ⟨i, -, -, hf⟩ := h.1
  simp [wNo] at hf
