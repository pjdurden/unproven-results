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
/-- Present total number density of the primordial species that have
already finished Hawking evaporation. -/
def World.evapNumDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, (if w.evaporated i then w.numDens i else 0)

/-- The universe is older than the evaporation time of the lightest
macroscopic hole, and the evaporated holes are numerous enough that one
per 1000 Planck masses of dark matter exists today. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * w.tP * 10 ^ 18 < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * w.evapNumDens

-- @@ Proof
lemma evap_lower (w : World) (i : ℕ) :
    5120 * Real.pi * w.tP * 10 ^ 18 ≤ w.evapTime i := by
  unfold World.evapTime
  have h1 : (10:ℝ) ^ 6 ≤ w.m0 i / w.mP := by
    rw [le_div_iff₀ w.mP_pos]; exact w.macroscopic i
  have h2 : ((10:ℝ) ^ 6) ^ 3 ≤ (w.m0 i / w.mP) ^ 3 := by gcongr
  have hp := Real.pi_pos
  have ht := w.tP_pos
  have hc : 0 ≤ 5120 * Real.pi * w.tP := by
    have : 0 < 5120 * Real.pi * w.tP := by
      apply mul_pos (mul_pos (by norm_num) hp) ht
    exact this.le
  calc 5120 * Real.pi * w.tP * 10 ^ 18
      = 5120 * Real.pi * w.tP * ((10:ℝ) ^ 6) ^ 3 := by norm_num
    _ ≤ 5120 * Real.pi * w.tP * (w.m0 i / w.mP) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 hc

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨hspec, hfrac, -⟩
  have hpos : 0 < w.rhoRem := by
    have := w.rhoDM_pos
    linarith
  constructor
  · have hne : w.rhoRem ≠ 0 := ne_of_gt hpos
    unfold World.rhoRem at hne
    obtain ⟨i, hi, hti⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hc : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i := by
      by_contra hc
      exact hti (if_neg hc)
    have hl := evap_lower w i
    have he : w.evapTime i < w.tUniv := hc.1
    linarith
  · have hle : w.rhoRem ≤ 10 * w.mP * w.evapNumDens := by
      unfold World.rhoRem World.evapNumDens
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hn := w.numDens_nonneg i
      have hm := w.mP_pos
      by_cases h1 : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
          w.tUniv < w.evapTime i + w.remLife i
      · rw [if_pos h1, if_pos h1.1]
        have hr : w.remMass i ≤ 10 * w.mP :=
          (hspec i (Finset.mem_range.mp hi) h1.1).2.2.1
        have hmul := mul_le_mul_of_nonneg_left hr hn
        linarith
      · rw [if_neg h1]
        by_cases h2 : w.evaporated i
        · rw [if_pos h2]
          exact mul_nonneg (mul_nonneg (by norm_num) hm.le) hn
        · rw [if_neg h2]
          simp
    calc w.rhoDM = 100 * (w.rhoDM / 100) := by ring
      _ ≤ 100 * (10 * w.mP * w.evapNumDens) :=
          mul_le_mul_of_nonneg_left (hfrac.trans hle) (by norm_num)
      _ = 1000 * w.mP * w.evapNumDens := by ring

/-- A world only one Planck time old: no hole could have evaporated yet. -/
def wYoung : World :=
  { mP := 1, tP := 1, lP := 1,
    mP_pos := one_pos, tP_pos := one_pos, lP_pos := one_pos,
    tUniv := 1, tUniv_pos := one_pos,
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

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wYoung, fun h => ?_⟩
  have h1 := h.1
  simp only [wYoung] at h1
  have hp := Real.pi_gt_three
  norm_num at h1
  nlinarith [h1, hp]
