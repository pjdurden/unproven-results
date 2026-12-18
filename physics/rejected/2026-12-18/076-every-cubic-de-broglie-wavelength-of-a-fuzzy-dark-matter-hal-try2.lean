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
/-- Mean number of particles of the species in one cubic de Broglie
    wavelength, when the total dark-matter energy density is `rhoEV`
    (in eV per cubic metre). -/
def particlesPerCell (w : World) (rhoEV : ℝ) : ℝ :=
  w.fraction * rhoEV / w.massEV * deBroglie w ^ 3

/-- Wherever the dark-matter density is at least 1 eV/cm³ (1e6 eV/m³),
    each cubic de Broglie wavelength holds at least 1e81 particles. -/
def Result (w : World) : Prop :=
  ∀ rhoEV : ℝ, 1e6 ≤ rhoEV → 1e81 ≤ particlesPerCell w rhoEV

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨_, hf, ⟨_, hm⟩, hl, _⟩ := h
  unfold Result
  intro ρ hρ
  unfold particlesPerCell
  rw [hf, one_mul]
  have hm0 := w.massEV_pos
  have hk : (0:ℝ) < kpc / 10 := by unfold kpc; norm_num
  have h1 : (1e26:ℝ) ≤ ρ / w.massEV := by
    rw [le_div_iff₀ hm0]
    linarith
  have h2 : (kpc / 10) ^ 3 ≤ deBroglie w ^ 3 := pow_le_pow_left₀ hk.le hl 3
  have h3 : (1e81:ℝ) ≤ 1e26 * (kpc / 10) ^ 3 := by unfold kpc; norm_num
  calc (1e81:ℝ) ≤ 1e26 * (kpc / 10) ^ 3 := h3
    _ ≤ ρ / w.massEV * deBroglie w ^ 3 :=
        mul_le_mul h1 h2 (by positivity) (by linarith)

/-- An ordinary 1 eV particle making up all of dark matter, at 100 km/s. -/
def heavy : World :=
  ⟨0, 1, one_pos, 1, zero_le_one, le_refl 1, 1e5, by norm_num, by norm_num [cLight]⟩

lemma heavy_dB_nonneg : 0 ≤ deBroglie heavy := by
  unfold deBroglie heavy hbar cLight eV
  dsimp only
  apply div_nonneg
  · nlinarith [Real.pi_pos]
  · norm_num

lemma heavy_dB_le : deBroglie heavy ≤ 1 := by
  unfold deBroglie heavy hbar cLight eV
  dsimp only
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [Real.pi_le_four, Real.pi_pos]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨heavy, fun h => ?_⟩
  have h1 := h 1e6 le_rfl
  have h3 : deBroglie heavy ^ 3 ≤ 1 := pow_le_one₀ heavy_dB_nonneg heavy_dB_le
  unfold particlesPerCell at h1
  have hf : heavy.fraction = 1 := rfl
  have hm : heavy.massEV = 1 := rfl
  rw [hf, hm] at h1
  norm_num at h1
  linarith
