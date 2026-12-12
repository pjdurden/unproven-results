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
/-- Local dark-matter density near the Sun: 0.4 GeV/cm³ = 4e14 eV/m³
    (mass-energy density divided by eV). -/
def rhoLocal : ℝ := 4e14

/-- Phase-space occupation number: number of particles of this species
    in one reduced de Broglie cube (λ / 2π)³ at the local density. -/
def occupancy (w : World) : ℝ :=
  w.fraction * (rhoLocal / w.massEV) * (deBroglie w / (2 * Real.pi)) ^ 3

/-- The halo is a macroscopically occupied classical wave field:
    more than 10^80 particles per de Broglie cell. -/
def Result (w : World) : Prop :=
  (1e80 : ℝ) ≤ occupancy w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨_, hf, ⟨_, hm2⟩, ⟨hl1, _⟩⟩ := h
  have A : (4e34 : ℝ) ≤ rhoLocal / w.massEV := by
    rw [le_div_iff₀ w.massEV_pos]
    unfold rhoLocal
    nlinarith
  have B : (3e17 : ℝ) ≤ deBroglie w / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)]
    unfold kpc at hl1
    nlinarith [Real.pi_le_four]
  have C : (3e17 : ℝ) ^ 3 ≤ (deBroglie w / (2 * Real.pi)) ^ 3 := by
    gcongr
  unfold Result occupancy
  rw [hf, one_mul]
  calc (1e80 : ℝ) ≤ 4e34 * (3e17) ^ 3 := by norm_num
    _ ≤ rhoLocal / w.massEV * (deBroglie w / (2 * Real.pi)) ^ 3 :=
        mul_le_mul A C (by positivity) (le_trans (by norm_num) A)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, le_refl _, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  unfold Result occupancy at h
  dsimp only at h
  norm_num at h
