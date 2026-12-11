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
/-- Solar-neighbourhood dark-matter energy density, 0.4 GeV/cm³, in eV per m³. -/
def rhoSun : ℝ := 4e14

/-- Mean number of particles of the species in one cubic de Broglie wavelength,
    for a total dark-matter density ρ given in eV per m³. -/
def occupation (w : World) (ρ : ℝ) : ℝ :=
  w.fraction * (ρ / w.massEV) * deBroglie w ^ 3

/-- Wherever the dark-matter density is at least the local value, each de Broglie
    volume holds at least 10^90 particles, and this is allowed by quantum statistics
    (boson, or within the Pauli limit 2s+1 per cell). -/
def Result (w : World) : Prop :=
  ∀ ρ : ℝ, rhoSun ≤ ρ →
    1e90 ≤ occupation w ρ ∧
    (Even w.twiceSpin ∨ occupation w ρ ≤ (w.twiceSpin : ℝ) + 1)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw ρ hρ
  obtain ⟨hspin, hfrac, ⟨_, hm⟩, ⟨hL, _⟩⟩ := hw
  refine ⟨?_, Or.inl hspin⟩
  have hm0 := w.massEV_pos
  have hρ' : (4e14 : ℝ) ≤ ρ := hρ
  have hk : (0 : ℝ) ≤ kpc / 10 := by norm_num [kpc]
  have h1 : (4e34 : ℝ) ≤ ρ / w.massEV := by
    rw [le_div_iff₀ hm0]
    nlinarith
  have h2 : (kpc / 10) ^ 3 ≤ deBroglie w ^ 3 := pow_le_pow_left₀ hk hL 3
  have h3 : (1e90 : ℝ) ≤ 4e34 * (kpc / 10) ^ 3 := by norm_num [kpc]
  have h4 : (0 : ℝ) ≤ (kpc / 10) ^ 3 := pow_nonneg hk 3
  unfold occupation
  rw [hfrac, one_mul]
  calc (1e90 : ℝ) ≤ 4e34 * (kpc / 10) ^ 3 := h3
    _ ≤ (ρ / w.massEV) * deBroglie w ^ 3 := mul_le_mul h1 h2 h4 (by linarith)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := (h rhoSun le_rfl).1
  unfold occupation at h1
  norm_num at h1
