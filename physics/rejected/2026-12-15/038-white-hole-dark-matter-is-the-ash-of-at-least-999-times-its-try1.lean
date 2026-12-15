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
/-- Mass radiated away by all holes that have finished evaporating,
per unit volume of the present universe (initial mass minus final mass,
counted at emission, with no redshift loss). -/
def World.radiated (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * (w.m0 i - w.remMass i) else 0

open Classical in
/-- Total interior volume of the end-state objects of evaporated holes,
per unit volume of the present universe. -/
def World.interior (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * w.remVol i else 0

/-- Radiated mass density in units of the observed dark-matter density. -/
def World.burnRatio (w : World) : ℝ := w.radiated / w.rhoDM

/-- The burn ratio is at least 999, its cube is capped by the age of the
universe, and its fourth power bounds the hidden interior volume below. -/
def Result (w : World) : Prop :=
  999 ≤ w.burnRatio ∧
  5120 * Real.pi * w.tP * w.burnRatio ^ 3 ≤ w.tUniv ∧
  (w.rhoDM / w.mP) * w.lP ^ 3 * w.burnRatio ^ 4 ≤ w.interior

-- @@ Proof
theorem tangent3 (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    3 * r ^ 2 * x - 2 * r ^ 3 ≤ x ^ 3 := by
  have h : 0 ≤ (x - r) ^ 2 * (x + 2 * r) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have e : (x - r) ^ 2 * (x + 2 * r) = x ^ 3 - 3 * r ^ 2 * x + 2 * r ^ 3 := by
    ring
  rw [e] at h
  linarith

theorem tangent4 (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    4 * r ^ 3 * x - 3 * r ^ 4 ≤ x ^ 4 := by
  have h : 0 ≤ (x - r) ^ 2 * (x ^ 2 + 2 * x * r + 3 * r ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have e : (x - r) ^ 2 * (x ^ 2 + 2 * x * r + 3 * r ^ 2)
      = x ^ 4 - 4 * r ^ 3 * x + 3 * r ^ 4 := by
    ring
  rw [e] at h
  linarith

theorem sum_lin (s : Finset ℕ) (f g : ℕ → ℝ) (c p q : ℝ) :
    c * (p * ∑ i ∈ s, f i - q * ∑ i ∈ s, g i)
      = ∑ i ∈ s, c * (p * f i - q * g i) := by
  first
    | rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
    | simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]

/-- One species: evaporation clock against radiated mass. -/
theorem termB (a m M u K T r : ℝ) (ha : 0 ≤ a) (hm : 0 < m) (hK : 0 < K)
    (hT : 0 < T) (hr : 0 ≤ r) (h1 : m ≤ u) (hM : 0 ≤ M)
    (he : K * (M / m) ^ 3 ≤ T) :
    K * (3 * r ^ 2 * (a * (M - u)) - 2 * r ^ 3 * (a * u)) ≤ T * (a * u) := by
  obtain ⟨x, hx⟩ : ∃ x, x = M / m := ⟨_, rfl⟩
  have hMx : M = x * m := ((eq_div_iff hm.ne').mp hx).symm
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg hM hm.le
  rw [← hx] at he
  have t := tangent3 x r hx0 hr
  have hu : 0 ≤ u := hm.le.trans h1
  have s0 : 3 * r ^ 2 * (M - u) - 2 * r ^ 3 * u
      ≤ m * (3 * r ^ 2 * x - 2 * r ^ 3) := by
    have p1 : 0 ≤ r ^ 2 * u := mul_nonneg (pow_nonneg hr 2) hu
    have p2 : r ^ 3 * m ≤ r ^ 3 * u :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hr 3)
    rw [hMx]
    nlinarith [p1, p2]
  have s1 : K * (3 * r ^ 2 * (M - u) - 2 * r ^ 3 * u) ≤ T * u := by
    calc K * (3 * r ^ 2 * (M - u) - 2 * r ^ 3 * u)
        ≤ K * (m * (3 * r ^ 2 * x - 2 * r ^ 3)) :=
          mul_le_mul_of_nonneg_left s0 hK.le
      _ ≤ K * (m * x ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t hm.le) hK.le
      _ = m * (K * x ^ 3) := by ring
      _ ≤ m * T := mul_le_mul_of_nonneg_left he hm.le
      _ = T * m := by ring
      _ ≤ T * u := mul_le_mul_of_nonneg_left h1 hT.le
  calc K * (3 * r ^ 2 * (a * (M - u)) - 2 * r ^ 3 * (a * u))
      = a * (K * (3 * r ^ 2 * (M - u) - 2 * r ^ 3 * u)) := by ring
    _ ≤ a * (T * u) := mul_le_mul_of_nonneg_left s1 ha
    _ = T * (a * u) := by ring

/-- One species: interior volume against radiated mass. -/
theorem termC (a m M u L V r : ℝ) (ha : 0 ≤ a) (hm : 0 < m) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (h1 : m ≤ u) (hM : 0 ≤ M)
    (hV : (M / m) ^ 4 * L ≤ V) :
    L * (4 * r ^ 3 * (a * (M - u)) - 3 * r ^ 4 * (a * u)) ≤ m * (a * V) := by
  obtain ⟨x, hx⟩ : ∃ x, x = M / m := ⟨_, rfl⟩
  have hMx : M = x * m := ((eq_div_iff hm.ne').mp hx).symm
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg hM hm.le
  rw [← hx] at hV
  have t := tangent4 x r hx0 hr
  have hu : 0 ≤ u := hm.le.trans h1
  have s0 : 4 * r ^ 3 * (M - u) - 3 * r ^ 4 * u
      ≤ m * (4 * r ^ 3 * x - 3 * r ^ 4) := by
    have p1 : 0 ≤ r ^ 3 * u := mul_nonneg (pow_nonneg hr 3) hu
    have p2 : r ^ 4 * m ≤ r ^ 4 * u :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hr 4)
    rw [hMx]
    nlinarith [p1, p2]
  have s1 : L * (4 * r ^ 3 * (M - u) - 3 * r ^ 4 * u) ≤ m * V := by
    calc L * (4 * r ^ 3 * (M - u) - 3 * r ^ 4 * u)
        ≤ L * (m * (4 * r ^ 3 * x - 3 * r ^ 4)) :=
          mul_le_mul_of_nonneg_left s0 hL
      _ ≤ L * (m * x ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t hm.le) hL
      _ = m * (x ^ 4 * L) := by ring
      _ ≤ m * V := mul_le_mul_of_nonneg_left hV hm.le
  calc L * (4 * r ^ 3 * (a * (M - u)) - 3 * r ^ 4 * (a * u))
      = a * (L * (4 * r ^ 3 * (M - u) - 3 * r ^ 4 * u)) := by ring
    _ ≤ a * (m * V) := mul_le_mul_of_nonneg_left s1 ha
    _ = m * (a * V) := by ring

theorem finalB (K T R D p : ℝ) (hK : 0 < K) (hT : 0 < T) (hR : 0 ≤ R)
    (hD : 0 < D) (hp : p ≤ D)
    (h : K * (3 * R ^ 2 * (R * D) - 2 * R ^ 3 * p) ≤ T * p) :
    K * R ^ 3 ≤ T := by
  have q : R ^ 3 * p ≤ R ^ 3 * D :=
    mul_le_mul_of_nonneg_left hp (pow_nonneg hR 3)
  have s : 3 * R ^ 2 * (R * D) - 2 * R ^ 3 * D
      ≤ 3 * R ^ 2 * (R * D) - 2 * R ^ 3 * p := by
    nlinarith [q]
  have key : K * R ^ 3 * D ≤ T * D := by
    calc K * R ^ 3 * D = K * (3 * R ^ 2 * (R * D) - 2 * R ^ 3 * D) := by ring
      _ ≤ K * (3 * R ^ 2 * (R * D) - 2 * R ^ 3 * p) :=
          mul_le_mul_of_nonneg_left s hK.le
      _ ≤ T * p := h
      _ ≤ T * D := mul_le_mul_of_nonneg_left hp hT.le
  exact le_of_mul_le_mul_right key hD

theorem finalC (L m I R D p : ℝ) (hL : 0 ≤ L) (hm : 0 < m) (hR : 0 ≤ R)
    (hp : p ≤ D)
    (h : L * (4 * R ^ 3 * (R * D) - 3 * R ^ 4 * p) ≤ m * I) :
    (D / m) * L * R ^ 4 ≤ I := by
  have q : R ^ 4 * p ≤ R ^ 4 * D :=
    mul_le_mul_of_nonneg_left hp (pow_nonneg hR 4)
  have s : 4 * R ^ 3 * (R * D) - 3 * R ^ 4 * D
      ≤ 4 * R ^ 3 * (R * D) - 3 * R ^ 4 * p := by
    nlinarith [q]
  have key : L * R ^ 4 * D ≤ I * m := by
    calc L * R ^ 4 * D = L * (4 * R ^ 3 * (R * D) - 3 * R ^ 4 * D) := by ring
      _ ≤ L * (4 * R ^ 3 * (R * D) - 3 * R ^ 4 * p) :=
          mul_le_mul_of_nonneg_left s hL
      _ ≤ m * I := h
      _ = I * m := by ring
  have e : (D / m) * L * R ^ 4 = (L * R ^ 4 * D) / m := by ring
  rw [e, div_le_iff₀ hm]
  exact key

/-- Under the hypothesis, remnant density, radiated mass and interior volume
are sums over the same species with the same nonnegative weights. -/
theorem weights (w : World) (h : Hypothesis w) :
    ∃ a : ℕ → ℝ,
      (∀ i ∈ Finset.range w.n, a i = 0 ∨ (w.evaporated i ∧ 0 ≤ a i)) ∧
      w.rhoRem = ∑ i ∈ Finset.range w.n, a i * w.remMass i ∧
      w.radiated = ∑ i ∈ Finset.range w.n, a i * (w.m0 i - w.remMass i) ∧
      w.interior = ∑ i ∈ Finset.range w.n, a i * w.remVol i := by
  classical
  refine ⟨fun i => if w.evaporated i then w.numDens i else 0, ?_, ?_, ?_, ?_⟩
  · intro i _
    by_cases he : w.evaporated i
    · right
      refine ⟨he, ?_⟩
      simpa [he] using w.numDens_nonneg i
    · left
      simp [he]
  · unfold World.rhoRem
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases he : w.evaporated i
    · obtain ⟨hf, -, -, -, hs, -, -⟩ := h.1 i (Finset.mem_range.mp hi) he
      have hc : w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
          w.tUniv < w.evapTime i + w.remLife i := ⟨he, hf, hs⟩
      first
        | (rw [if_pos hc]; simp [he])
        | simp [he, hf, hs]
    · have hc : ¬ (w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
          w.tUniv < w.evapTime i + w.remLife i) := fun hc => he hc.1
      first
        | (rw [if_neg hc]; simp [he])
        | simp [he]
  · unfold World.radiated
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : w.evaporated i <;> simp [he]
  · unfold World.interior
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : w.evaporated i <;> simp [he]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨a, ha, hrem, hrad, hint⟩ := weights w h
  have hm := w.mP_pos
  have hD := w.rhoDM_pos
  have hT := w.tUniv_pos
  have hK : 0 < 5120 * Real.pi * w.tP :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) w.tP_pos
  have hL : 0 ≤ w.lP ^ 3 := pow_nonneg w.lP_pos.le 3
  have hle : w.rhoRem ≤ w.rhoDM := by
    have h1 := h.2.2
    have h2 := w.rhoOther_nonneg
    linarith
  have hge : w.rhoDM / 100 ≤ w.rhoRem := h.2.1
  have hM : ∀ i, 0 ≤ w.m0 i := fun i =>
    le_trans (mul_nonneg (by norm_num) hm.le) (w.macroscopic i)
  have hA : 99999 * w.rhoRem ≤ w.radiated := by
    rw [hrem, hrad, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases ha i hi with h0 | ⟨he, h0⟩
    · simp [h0]
    · obtain ⟨-, -, hr, -, -, -, -⟩ := h.1 i (Finset.mem_range.mp hi) he
      have hx := w.macroscopic i
      have hs : 99999 * w.remMass i ≤ w.m0 i - w.remMass i := by
        norm_num at hx
        linarith
      calc 99999 * (a i * w.remMass i) = a i * (99999 * w.remMass i) := by ring
        _ ≤ a i * (w.m0 i - w.remMass i) := mul_le_mul_of_nonneg_left hs h0
  have hB : ∀ r : ℝ, 0 ≤ r →
      5120 * Real.pi * w.tP * (3 * r ^ 2 * w.radiated - 2 * r ^ 3 * w.rhoRem)
        ≤ w.tUniv * w.rhoRem := by
    intro r hr
    rw [hrem, hrad, sum_lin, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases ha i hi with h0 | ⟨he, h0⟩
    · simp [h0]
    · obtain ⟨-, h1, -, -, -, -, -⟩ := h.1 i (Finset.mem_range.mp hi) he
      have he' : 5120 * Real.pi * w.tP * (w.m0 i / w.mP) ^ 3 < w.tUniv := he
      exact termB (a i) w.mP (w.m0 i) (w.remMass i) (5120 * Real.pi * w.tP)
        w.tUniv r h0 hm hK hT hr h1 (hM i) he'.le
  have hC : ∀ r : ℝ, 0 ≤ r →
      w.lP ^ 3 * (4 * r ^ 3 * w.radiated - 3 * r ^ 4 * w.rhoRem)
        ≤ w.mP * w.interior := by
    intro r hr
    rw [hrem, hrad, hint, sum_lin, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases ha i hi with h0 | ⟨he, h0⟩
    · simp [h0]
    · obtain ⟨-, h1, -, -, -, hV, -⟩ := h.1 i (Finset.mem_range.mp hi) he
      exact termC (a i) w.mP (w.m0 i) (w.remMass i) (w.lP ^ 3)
        (w.remVol i) r h0 hm hL hr h1 (hM i) hV
  have hdef : w.burnRatio = w.radiated / w.rhoDM := rfl
  have hmul : w.radiated = w.burnRatio * w.rhoDM :=
    ((eq_div_iff hD.ne').mp hdef).symm
  have hR : 999 ≤ w.burnRatio := by
    rw [hdef, le_div_iff₀ hD]
    linarith
  have hR0 : 0 ≤ w.burnRatio := by linarith
  have b := hB w.burnRatio hR0
  have c := hC w.burnRatio hR0
  rw [hmul] at b c
  unfold Result
  exact ⟨hR,
    finalB _ _ _ _ _ hK hT hR0 hD hle b,
    finalC _ _ _ _ _ _ hL hm hR0 hle c⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  have h1 : 999 ≤ wNo.burnRatio := h.1
  have h3 : (wNo.rhoDM / wNo.mP) * wNo.lP ^ 3 * wNo.burnRatio ^ 4
      ≤ wNo.interior := h.2.2
  have hI : wNo.interior = 0 := by
    unfold World.interior
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show wNo.remVol i = 0 from rfl, mul_zero, ite_self]
  have hb : 0 < wNo.burnRatio := by linarith
  have hpos : 0 < (wNo.rhoDM / wNo.mP) * wNo.lP ^ 3 * wNo.burnRatio ^ 4 :=
    mul_pos (mul_pos (div_pos wNo.rhoDM_pos wNo.mP_pos)
      (pow_pos wNo.lP_pos 3)) (pow_pos hb 4)
  rw [hI] at h3
  exact absurd h3 (not_le.mpr hpos)
