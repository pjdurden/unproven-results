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
/-- Local dark-matter density near the Sun, 0.3 GeV/cm³, written in eV per m³. -/
def rhoLocal : ℝ := 3e14

/-- Number of particles of this species in a cube one de Broglie wavelength on a side
    (equivalently, the occupation number per phase-space cell h³). -/
def occupancy (w : World) : ℝ :=
  w.fraction * rhoLocal / w.massEV * deBroglie w ^ 3

/-- Each de Broglie cell holds at least 10^89 dark-matter particles. -/
def Result (w : World) : Prop := 1e89 ≤ occupancy w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨_, hf, ⟨_, hm⟩, hl, _⟩ := h
  unfold Result occupancy
  rw [hf, one_mul]
  have hk : (0:ℝ) ≤ kpc / 10 := by norm_num [kpc]
  have hr : (0:ℝ) ≤ rhoLocal := by norm_num [rhoLocal]
  have h1 : rhoLocal / 1e-20 ≤ rhoLocal / w.massEV :=
    div_le_div_of_nonneg_left hr w.massEV_pos hm
  have h2 : (kpc / 10) ^ 3 ≤ deBroglie w ^ 3 := pow_le_pow_left₀ hk hl 3
  have h3 : (1e89:ℝ) ≤ rhoLocal / 1e-20 * (kpc / 10) ^ 3 := by
    norm_num [rhoLocal, kpc]
  have h4 : (0:ℝ) ≤ rhoLocal / 1e-20 := by norm_num [rhoLocal]
  calc (1e89:ℝ) ≤ rhoLocal / 1e-20 * (kpc / 10) ^ 3 := h3
    _ ≤ rhoLocal / w.massEV * deBroglie w ^ 3 :=
      mul_le_mul h1 h2 (pow_nonneg hk 3) (le_trans h4 h1)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, le_refl _, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  unfold Result occupancy at h
  dsimp only at h
  simp only [zero_mul, zero_div] at h
  norm_num at h
