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
/-- Rest mass of the particle in kilograms. -/
def particleMassKg (w : World) : ℝ :=
  w.massEV * eV / cLight ^ 2

/-- Mean number of particles of this species in a cube whose side is
    their de Broglie wavelength, when the total dark-matter mass density
    is `ρ` (kg / m³). -/
def occupation (w : World) (ρ : ℝ) : ℝ :=
  w.fraction * ρ * deBroglie w ^ 3 / particleMassKg w

/-- Wherever the dark-matter density is at least 1e-23 kg/m³, more than
    1e88 particles share each de Broglie volume. -/
def Result (w : World) : Prop :=
  ∀ ρ : ℝ, 1e-23 ≤ ρ → 1e88 ≤ occupation w ρ

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h ρ hρ
  obtain ⟨_, hf, ⟨_, hm⟩, ⟨hl, _⟩⟩ := h
  unfold occupation particleMassKg
  rw [hf, one_mul]
  have hL0 : (0 : ℝ) < kpc / 10 := by unfold kpc; norm_num
  have hL3 : (kpc / 10) ^ 3 ≤ deBroglie w ^ 3 := pow_le_pow_left₀ hL0.le hl 3
  have hc : (0 : ℝ) < eV / cLight ^ 2 := by norm_num [eV, cLight]
  rw [show w.massEV * eV / cLight ^ 2 = w.massEV * (eV / cLight ^ 2) by ring]
  have hden : 0 < w.massEV * (eV / cLight ^ 2) := mul_pos w.massEV_pos hc
  rw [le_div_iff₀ hden]
  have h1 : (1e88 : ℝ) * (w.massEV * (eV / cLight ^ 2))
      ≤ 1e88 * (1e-20 * (eV / cLight ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hc.le) (by norm_num)
  have h1' : (1e88 : ℝ) * (1e-20 * (eV / cLight ^ 2)) ≤ 1.8e32 := by
    norm_num [eV, cLight]
  have hρ0 : (0 : ℝ) ≤ ρ := by linarith
  have h2 : (1e-23 : ℝ) * (kpc / 10) ^ 3 ≤ ρ * deBroglie w ^ 3 :=
    mul_le_mul hρ hL3 (pow_nonneg hL0.le 3) hρ0
  have h3 : (1.8e32 : ℝ) ≤ 1e-23 * (kpc / 10) ^ 3 := by
    norm_num [kpc]
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, le_refl _, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h 1e-23 (le_refl _)
  unfold occupation at h1
  norm_num at h1
