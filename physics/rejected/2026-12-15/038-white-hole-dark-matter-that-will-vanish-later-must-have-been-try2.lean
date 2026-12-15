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
/-- Species `i` is present today as white-hole remnants: its holes have
evaporated, became white holes, and those white holes still exist. -/
def World.remnantToday (w : World) (i : ℕ) : Prop :=
  w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
    w.tUniv < w.evapTime i + w.remLife i

open Classical in
/-- Density (per unit volume of the present universe) of today's remnants
whose white-hole phase has not ended by time `T`. -/
def World.aliveAt (w : World) (T : ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.remnantToday i ∧ T < w.evapTime i + w.remLife i
    then w.numDens i * w.remMass i else 0

open Classical in
/-- Density (per unit volume of the present universe) of today's remnants
that had already formed by time `s`. -/
def World.bornBy (w : World) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.remnantToday i ∧ w.evapTime i ≤ s
    then w.numDens i * w.remMass i else 0

/-- If `s` is at least `5120 π t_P (T/t_P)^(3/4)`, written here without
fractional powers, then all dark matter missing at time `T` was already in
remnant form by time `s`, and the remnants concerned are not an empty set. -/
def Result (w : World) : Prop :=
  ∀ s T : ℝ, 0 ≤ s →
    (T / w.tP) ^ 3 ≤ (s / (5120 * Real.pi * w.tP)) ^ 4 →
      w.rhoDM - (w.rhoOther + w.aliveAt T) ≤ w.bornBy s ∧
      0 < w.aliveAt T + w.bornBy s

-- @@ Proof
/-- Eliminating the parent mass between the cubic evaporation clock and the
quartic white-hole clock: death by `T` forces birth by `s`. -/
lemma clock (t x s T L : ℝ) (ht : 0 < t) (hs : 0 ≤ s)
    (hL : t * x ^ 4 ≤ L)
    (hST : (T / t) ^ 3 ≤ (s / (5120 * Real.pi * t)) ^ 4)
    (hT : 5120 * Real.pi * t * x ^ 3 + L ≤ T) :
    5120 * Real.pi * t * x ^ 3 ≤ s := by
  have hpi := Real.pi_pos
  have hc : 0 < 5120 * Real.pi * t := by positivity
  by_cases hx : 0 ≤ x
  · have h0 : 0 ≤ 5120 * Real.pi * t * x ^ 3 :=
      mul_nonneg hc.le (pow_nonneg hx 3)
    have h1 : x ^ 4 ≤ T / t := by
      rw [le_div_iff₀ ht]
      have hcomm : x ^ 4 * t = t * x ^ 4 := by ring
      rw [hcomm]
      linarith
    have h2 : (x ^ 4) ^ 3 ≤ (T / t) ^ 3 :=
      pow_le_pow_left₀ (pow_nonneg hx 4) h1 3
    have h3 : (x ^ 3) ^ 4 ≤ (s / (5120 * Real.pi * t)) ^ 4 := by
      have e : (x ^ 3) ^ 4 = (x ^ 4) ^ 3 := by ring
      rw [e]
      exact h2.trans hST
    have hS : 0 ≤ s / (5120 * Real.pi * t) := div_nonneg hs hc.le
    have h4 : x ^ 3 ≤ s / (5120 * Real.pi * t) := by
      by_contra hcon
      have h' : s / (5120 * Real.pi * t) < x ^ 3 := not_le.mp hcon
      have h5 : (s / (5120 * Real.pi * t)) ^ 4 < (x ^ 3) ^ 4 := by
        first
          | exact pow_lt_pow_left₀ h' hS (by norm_num)
          | exact pow_lt_pow_left₀ h' hS 4 (by norm_num)
          | gcongr
      exact absurd h3 (not_le.mpr h5)
    rw [le_div_iff₀ hc] at h4
    calc 5120 * Real.pi * t * x ^ 3
        = x ^ 3 * (5120 * Real.pi * t) := by ring
      _ ≤ s := h4
  · have hx' : x ≤ 0 := (not_le.mp hx).le
    have h3 : x ^ 3 ≤ 0 := by
      have e : x ^ 3 = x * x ^ 2 := by ring
      rw [e]
      exact mul_nonpos_iff.2 (Or.inr ⟨hx', sq_nonneg x⟩)
    have h4 : 5120 * Real.pi * t * x ^ 3 ≤ 0 :=
      mul_nonpos_iff.2 (Or.inl ⟨hc.le, h3⟩)
    exact h4.trans hs

/-- Every remnant of today either outlives `T` or was born by `s`. -/
lemma remnant_split (w : World) (h : Hypothesis w) (s T : ℝ) (hs : 0 ≤ s)
    (hST : (T / w.tP) ^ 3 ≤ (s / (5120 * Real.pi * w.tP)) ^ 4) :
    w.rhoRem ≤ w.aliveAt T + w.bornBy s := by
  unfold World.rhoRem World.aliveAt World.bornBy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i < w.n := Finset.mem_range.mp hi
  have hnm : 0 ≤ w.numDens i * w.remMass i :=
    mul_nonneg (w.numDens_nonneg i) (w.remMass_nonneg i)
  by_cases hr : w.remnantToday i
  · have hr' : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i := hr
    rw [if_pos hr']
    by_cases hT : T < w.evapTime i + w.remLife i
    · have hA : w.remnantToday i ∧ T < w.evapTime i + w.remLife i := ⟨hr, hT⟩
      rw [if_pos hA]
      refine le_add_of_nonneg_right ?_
      split_ifs <;> first | exact hnm | exact le_refl _
    · obtain ⟨_, _, _, hL, _⟩ := h.1 i hin hr'.1
      have hD : 5120 * Real.pi * w.tP * (w.m0 i / w.mP) ^ 3 + w.remLife i ≤ T :=
        not_lt.mp hT
      have hb : w.evapTime i ≤ s :=
        clock w.tP (w.m0 i / w.mP) s T (w.remLife i) w.tP_pos hs hL hST hD
      have hB : w.remnantToday i ∧ w.evapTime i ≤ s := ⟨hr, hb⟩
      rw [if_pos hB]
      refine le_add_of_nonneg_left ?_
      split_ifs <;> first | exact hnm | exact le_refl _
  · have hr' : ¬ (w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i) := hr
    rw [if_neg hr']
    refine add_nonneg ?_ ?_
    · split_ifs <;> first | exact hnm | exact le_refl _
    · split_ifs <;> first | exact hnm | exact le_refl _

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h s T hs hST
  have key := remnant_split w h s T hs hST
  have h1 : w.rhoDM / 100 ≤ w.rhoRem := h.2.1
  have h2 : w.rhoDM = w.rhoRem + w.rhoOther := h.2.2
  have h3 := w.rhoDM_pos
  constructor
  · linarith
  · linarith

/-- The world `wYes` with a shorter white-hole lifetime. The remnants still
survive until today and are all of the dark matter, but the quartic lifetime
law fails. -/
def wFlat : World :=
  { wYes with remLife := fun _ => 2 * 10 ^ 23 }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wFlat, fun h => ?_⟩
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hev : ∀ i, wFlat.evapTime i = 5120 * 10 ^ 18 * Real.pi := by
    intro i
    show 5120 * Real.pi * 1 * ((10 ^ 6 : ℝ) / 1) ^ 3 = 5120 * 10 ^ 18 * Real.pi
    ring
  have hlf : ∀ i, wFlat.remLife i = 2 * 10 ^ 23 := fun _ => rfl
  have hST : ((3 * 10 ^ 23 : ℝ) / wFlat.tP) ^ 3 ≤
      ((5120 * Real.pi * (5 * 10 ^ 17)) / (5120 * Real.pi * wFlat.tP)) ^ 4 := by
    have e : (5120 * Real.pi * (5 * 10 ^ 17)) / (5120 * Real.pi * wFlat.tP)
        = 5 * 10 ^ 17 := by
      show (5120 * Real.pi * (5 * 10 ^ 17)) / (5120 * Real.pi * 1)
        = (5 * 10 ^ 17 : ℝ)
      have hne : 5120 * Real.pi * 1 ≠ 0 := by positivity
      rw [div_eq_iff hne]
      ring
    rw [e]
    show ((3 * 10 ^ 23 : ℝ) / 1) ^ 3 ≤ (5 * 10 ^ 17) ^ 4
    norm_num
  have h1 := (h (5120 * Real.pi * (5 * 10 ^ 17)) (3 * 10 ^ 23)
    (by positivity) hST).1
  have hA : wFlat.aliveAt (3 * 10 ^ 23) = 0 := by
    unfold World.aliveAt
    apply Finset.sum_eq_zero
    intro i _
    refine if_neg ?_
    rintro ⟨_, hlt⟩
    rw [hev i, hlf i] at hlt
    linarith
  have hB : wFlat.bornBy (5120 * Real.pi * (5 * 10 ^ 17)) = 0 := by
    unfold World.bornBy
    apply Finset.sum_eq_zero
    intro i _
    refine if_neg ?_
    rintro ⟨_, hle⟩
    rw [hev i] at hle
    linarith
  have hD : wFlat.rhoDM = 1 := rfl
  have hO : wFlat.rhoOther = 0 := rfl
  rw [hA, hB, hD, hO] at h1
  norm_num at h1
