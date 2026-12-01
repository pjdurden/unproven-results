-- @@ Hyp
/-! Fuzzy dark matter (Hui, Ostriker, Tremaine, Witten 2016).
    SI constants (CODATA exact or recommended values). -/
def hbar : ℝ := 1.054571817e-34        -- J s
def cLight : ℝ := 299792458            -- m / s
def eV : ℝ := 1.602176634e-19          -- J
def kpc : ℝ := 3.0856775814913673e19   -- m

/-- A model world: one candidate dark-matter particle species and the
    galactic setting it lives in. The fields are only modelling data and
    sanity assumptions. Nothing about the hypothesis is built in. -/
structure World : Type where
  /-- twice the spin of the dark-matter particle (spin = twiceSpin / 2) -/
  twiceSpin : ℕ
  /-- rest mass of the particle, in eV (m c² / eV) -/
  massEV : ℝ
  massEV_pos : 0 < massEV
  /-- fraction of the total dark-matter density made of this species -/
  fraction : ℝ
  fraction_nonneg : 0 ≤ fraction
  fraction_le_one : fraction ≤ 1
  /-- typical speed of the particles in galactic halos (m/s) -/
  vHalo : ℝ
  vHalo_pos : 0 < vHalo
  vHalo_lt_c : vHalo < cLight

/-- Non-relativistic de Broglie wavelength λ = 2πħ / (m v),
    with m = massEV · eV / c², in metres. -/
def deBroglie (w : World) : ℝ :=
  2 * Real.pi * hbar * cLight ^ 2 / (w.massEV * eV * w.vHalo)

/-- The claim: all of dark matter is a boson (integer spin) with mass
    between 1e-22 and 1e-20 eV, and its de Broglie wavelength in galactic
    halos is on the kiloparsec scale (taken here as 0.1 kpc to 10 kpc). -/
def Hypothesis (w : World) : Prop :=
  Even w.twiceSpin ∧
  w.fraction = 1 ∧
  (1e-22 ≤ w.massEV ∧ w.massEV ≤ 1e-20) ∧
  (kpc / 10 ≤ deBroglie w ∧ deBroglie w ≤ 10 * kpc)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨⟨0, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  unfold Hypothesis deBroglie
  dsimp only
  refine ⟨⟨0, rfl⟩, rfl, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · unfold kpc hbar cLight eV
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.pi_gt_three, Real.pi_le_four]
  · unfold kpc hbar cLight eV
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [Real.pi_gt_three, Real.pi_le_four]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h.2.1
  dsimp only at h1
  norm_num at h1

-- @@ Stmt
/-- Local dark-matter density near the Sun: 0.3 GeV/cm³ = 3e14 eV per m³. -/
def rhoLocalEV : ℝ := 3e14

/-- Mean number of particles of this species in one de Broglie volume λ³
    at the local dark-matter density (the occupation number of the wave). -/
def occupation (w : World) : ℝ :=
  w.fraction * rhoLocalEV / w.massEV * deBroglie w ^ 3

/-- The local dark-matter wave has at least 1e89 quanta per de Broglie cell:
    it is a classical field, not a dilute gas of particles. -/
def Result (w : World) : Prop :=
  (1e89 : ℝ) ≤ occupation w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, hf, ⟨_, hmu⟩, ⟨hlam, _⟩⟩ := h
  have hm := w.massEV_pos
  have hk : (0 : ℝ) < kpc / 10 := by unfold kpc; norm_num
  have key : occupation w = 3e14 / w.massEV * deBroglie w ^ 3 := by
    unfold occupation rhoLocalEV
    rw [hf]
    ring
  have hd : (3e34 : ℝ) ≤ 3e14 / w.massEV := by
    rw [le_div_iff₀ hm]
    have hmul := mul_le_mul_of_nonneg_left hmu (by norm_num : (0 : ℝ) ≤ 3e34)
    have hc : (3e34 : ℝ) * 1e-20 = 3e14 := by norm_num
    linarith
  have h3 : (kpc / 10) ^ 3 ≤ deBroglie w ^ 3 := pow_le_pow_left₀ hk.le hlam 3
  have hprod : (3e34 : ℝ) * (kpc / 10) ^ 3 ≤ 3e14 / w.massEV * deBroglie w ^ 3 :=
    mul_le_mul hd h3 (pow_nonneg hk.le 3) (div_nonneg (by norm_num) hm.le)
  have hnum : (1e89 : ℝ) ≤ 3e34 * (kpc / 10) ^ 3 := by
    unfold kpc
    norm_num
  unfold Result
  rw [key]
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  unfold Result occupation at h
  dsimp only at h
  norm_num at h
