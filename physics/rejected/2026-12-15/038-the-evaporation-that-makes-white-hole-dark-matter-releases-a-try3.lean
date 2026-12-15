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
/-- Mass lost to Hawking evaporation, per unit volume of the present universe,
by all holes that have finished evaporating by time `s` (and by today):
initial mass minus end-state mass, weighted by number density. The definition
does not refer to what the holes became, nor to dark matter. -/
def World.lostBy (w : World) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.evapTime i ≤ s
    then w.numDens i * (w.m0 i - w.remMass i) else 0

/-- The total mass lost by evaporated holes is at least 999 times the
dark-matter density, and the mass lost by holes finished by time `s` is at most
the dark-matter density times the cube root of `s / (5120 π t_P)`. -/
def Result (w : World) : Prop :=
  999 * w.rhoDM ≤ w.lostBy w.tUniv ∧
  ∀ s : ℝ, 0 ≤ s →
    w.lostBy s ≤
      w.rhoDM * (s / (5120 * Real.pi * w.tP)) ^ ((1 : ℝ) / 3)

-- @@ Proof
theorem cube_le {y c : ℝ} (hc : 0 ≤ c) (h : y ^ 3 ≤ c ^ 3) : y ≤ c := by
  by_contra hlt
  have hlt' : c < y := not_le.mp hlt
  have hy : 0 < y := lt_of_le_of_lt hc hlt'
  have hq : 0 < y ^ 2 + y * c + c ^ 2 := by positivity
  have hp : 0 < (y - c) * (y ^ 2 + y * c + c ^ 2) :=
    mul_pos (sub_pos.mpr hlt') hq
  have e : (y - c) * (y ^ 2 + y * c + c ^ 2) = y ^ 3 - c ^ 3 := by ring
  rw [e] at hp
  linarith

theorem coef_pos (w : World) : 0 < 5120 * Real.pi * w.tP :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) w.tP_pos

/-- A hole that finished by time `s` had initial mass at most `c` Planck
masses, where `c` is the cube root of `s / (5120 π t_P)`. -/
theorem size_of_time (w : World) (i : ℕ) (s c : ℝ) (hc : 0 ≤ c)
    (hcs : s = 5120 * Real.pi * w.tP * c ^ 3) (hs : w.evapTime i ≤ s) :
    w.m0 i ≤ c * w.mP := by
  have h0 : 5120 * Real.pi * w.tP * (w.m0 i / w.mP) ^ 3 ≤ s := hs
  have h1 : 5120 * Real.pi * w.tP * (w.m0 i / w.mP) ^ 3 ≤
      5120 * Real.pi * w.tP * c ^ 3 := le_trans h0 (le_of_eq hcs)
  have h2 : (w.m0 i / w.mP) ^ 3 ≤ c ^ 3 :=
    le_of_mul_le_mul_left h1 (coef_pos w)
  have h3 : w.m0 i / w.mP ≤ c := cube_le hc h2
  exact (div_le_iff₀ w.mP_pos).mp h3

/-- The mass lost is at least 99999 times the remnant density. -/
theorem floor_aux (w : World) (h : Hypothesis w) :
    99999 * w.rhoRem ≤ w.lostBy w.tUniv := by
  unfold World.rhoRem World.lostBy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i < w.n := Finset.mem_range.mp hi
  by_cases he : w.evaporated i
  · obtain ⟨hf, h1, h2, -, h5, -, -⟩ := h.1 i hin he
    have hlt : w.evapTime i < w.tUniv := he
    have hr : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i := ⟨he, hf, h5⟩
    have hl : w.evaporated i ∧ w.evapTime i ≤ w.tUniv := ⟨he, hlt.le⟩
    rw [if_pos hr, if_pos hl]
    have hm := w.macroscopic i
    have hn := w.numDens_nonneg i
    have key : 99999 * w.remMass i ≤ w.m0 i - w.remMass i := by linarith
    calc 99999 * (w.numDens i * w.remMass i)
        = w.numDens i * (99999 * w.remMass i) := by ring
      _ ≤ w.numDens i * (w.m0 i - w.remMass i) :=
          mul_le_mul_of_nonneg_left key hn
  · have hr : ¬ (w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i) := fun hc => he hc.1
    have hl : ¬ (w.evaporated i ∧ w.evapTime i ≤ w.tUniv) :=
      fun hc => he hc.1
    rw [if_neg hr, if_neg hl] <;> simp

/-- The mass lost by time `s` is at most `c` times the remnant density. -/
theorem cap_aux (w : World) (h : Hypothesis w) (s c : ℝ) (hc : 0 ≤ c)
    (hcs : s = 5120 * Real.pi * w.tP * c ^ 3) :
    w.lostBy s ≤ w.rhoRem * c := by
  unfold World.rhoRem World.lostBy
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i < w.n := Finset.mem_range.mp hi
  have hn := w.numDens_nonneg i
  have h4 := w.remMass_nonneg i
  by_cases he : w.evaporated i
  · obtain ⟨hf, h1, -, -, h5, -, -⟩ := h.1 i hin he
    have hr : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i := ⟨he, hf, h5⟩
    rw [if_pos hr]
    by_cases hs : w.evapTime i ≤ s
    · have hl : w.evaporated i ∧ w.evapTime i ≤ s := ⟨he, hs⟩
      rw [if_pos hl]
      have hx : w.m0 i ≤ c * w.mP := size_of_time w i s c hc hcs hs
      have h3 : c * w.mP ≤ c * w.remMass i := mul_le_mul_of_nonneg_left h1 hc
      have h6 : c * w.remMass i = w.remMass i * c := mul_comm _ _
      have key : w.m0 i - w.remMass i ≤ w.remMass i * c := by
        rw [← h6]
        linarith
      calc w.numDens i * (w.m0 i - w.remMass i)
          ≤ w.numDens i * (w.remMass i * c) :=
            mul_le_mul_of_nonneg_left key hn
        _ = w.numDens i * w.remMass i * c := by ring
    · have hl : ¬ (w.evaporated i ∧ w.evapTime i ≤ s) := fun hc' => hs hc'.2
      rw [if_neg hl]
      exact mul_nonneg (mul_nonneg hn h4) hc
  · have hr : ¬ (w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i) := fun hc' => he hc'.1
    have hl : ¬ (w.evaporated i ∧ w.evapTime i ≤ s) := fun hc' => he hc'.1
    rw [if_neg hr, if_neg hl] <;> simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Result
  refine ⟨?_, fun s hs => ?_⟩
  · have h1 := floor_aux w h
    have h2 : w.rhoDM / 100 ≤ w.rhoRem := h.2.1
    have h3 := w.rhoDM_pos
    linarith
  · have hA := coef_pos w
    have hq : 0 ≤ s / (5120 * Real.pi * w.tP) := div_nonneg hs hA.le
    have hc : 0 ≤ (s / (5120 * Real.pi * w.tP)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg hq _
    have hc3 : ((s / (5120 * Real.pi * w.tP)) ^ ((1 : ℝ) / 3)) ^ 3 =
        s / (5120 * Real.pi * w.tP) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
      norm_num
    have hcs : s = 5120 * Real.pi * w.tP *
        ((s / (5120 * Real.pi * w.tP)) ^ ((1 : ℝ) / 3)) ^ 3 :=
      ((eq_div_iff hA.ne').mp hc3).symm.trans (mul_comm _ _)
    have h1 := cap_aux w h s _ hc hcs
    have h2 : w.rhoRem ≤ w.rhoDM := by
      have h3 : w.rhoDM = w.rhoRem + w.rhoOther := h.2.2
      have h4 := w.rhoOther_nonneg
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hc)

/-- Holes that evaporate completely, at number density 2. -/
def wFlash : World :=
  { wNo with
    numDens := fun _ => 2
    numDens_nonneg := fun _ => by norm_num }

/-- The cap fails when evaporated holes leave nothing behind. -/
theorem needs : ∃ w, ¬ Result w := by
  have hT : wFlash.evapTime 0 = 5120 * Real.pi * ((10 : ℝ) ^ 6) ^ 3 := by
    show 5120 * Real.pi * 1 * ((10 : ℝ) ^ 6 / 1) ^ 3 = _
    ring
  have hE : wFlash.evaporated 0 := by
    show wFlash.evapTime 0 < (10 : ℝ) ^ 23
    rw [hT]
    nlinarith [Real.pi_le_four]
  have hlost : wFlash.lostBy (wFlash.evapTime 0) = 2 * 10 ^ 6 := by
    have hc : wFlash.evaporated 0 ∧ wFlash.evapTime 0 ≤ wFlash.evapTime 0 :=
      ⟨hE, le_refl _⟩
    unfold World.lostBy
    rw [show wFlash.n = 1 from rfl, Finset.sum_range_one, if_pos hc]
    show (2 : ℝ) * ((10 : ℝ) ^ 6 - 0) = 2 * 10 ^ 6
    norm_num
  have hq : wFlash.evapTime 0 / (5120 * Real.pi * wFlash.tP) =
      ((10 : ℝ) ^ 6) ^ 3 := by
    rw [hT]
    show 5120 * Real.pi * ((10 : ℝ) ^ 6) ^ 3 / (5120 * Real.pi * 1) =
      ((10 : ℝ) ^ 6) ^ 3
    have hpi := Real.pi_pos
    have hA : (5120 * Real.pi * 1 : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff hA]
    ring
  have hr : (((10 : ℝ) ^ 6) ^ 3) ^ ((1 : ℝ) / 3) = (10 : ℝ) ^ 6 := by
    have h10 : (0 : ℝ) ≤ (10 : ℝ) ^ 6 := by positivity
    rw [← Real.rpow_natCast ((10 : ℝ) ^ 6) 3, ← Real.rpow_mul h10]
    norm_num
  have hs0 : 0 ≤ wFlash.evapTime 0 := by
    have hpi := Real.pi_pos
    rw [hT]
    positivity
  refine ⟨wFlash, fun h => ?_⟩
  have h1 : wFlash.lostBy (wFlash.evapTime 0) ≤
      wFlash.rhoDM * (wFlash.evapTime 0 / (5120 * Real.pi * wFlash.tP)) ^
        ((1 : ℝ) / 3) := h.2 _ hs0
  rw [hlost, hq, hr] at h1
  have h2 : (2 : ℝ) * 10 ^ 6 ≤ 1 * 10 ^ 6 := h1
  norm_num at h2

/-- A world with no primordial holes at all. -/
def wEmpty : World := { wNo with n := 0 }

/-- The floor also fails in some world. -/
theorem floor_needs :
    ∃ w : World, ¬ (999 * w.rhoDM ≤ w.lostBy w.tUniv) := by
  refine ⟨wEmpty, fun h => ?_⟩
  have h0 : wEmpty.lostBy wEmpty.tUniv = 0 := by
    unfold World.lostBy
    rw [show wEmpty.n = 0 from rfl, Finset.sum_range_zero]
  rw [h0] at h
  have h2 : (999 : ℝ) * 1 ≤ 0 := h
  norm_num at h2
