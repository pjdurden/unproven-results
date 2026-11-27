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
/-- Local dark-matter energy density, taken conservatively as 0.1 GeV/cm³,
    expressed in eV per cubic metre. -/
def rhoDM_eV : ℝ := 1e14

/-- Number density (per m³) of the species: its share of the dark-matter
    density divided by its rest energy. -/
def numberDensity (w : World) : ℝ :=
  w.fraction * rhoDM_eV / w.massEV

/-- Number of particles of the species in a cube one de Broglie
    wavelength on a side (phase-space occupancy). -/
def cellOccupancy (w : World) : ℝ :=
  numberDensity w * deBroglie w ^ 3

/-- The species is a highly occupied classical wave (at least 1e80 particles
    per de Broglie cell), and this is consistent with quantum statistics:
    occupancy above the number of spin states requires a boson. -/
def Result (w : World) : Prop :=
  1e80 ≤ cellOccupancy w ∧
  ((w.twiceSpin : ℝ) + 1 < cellOccupancy w → Even w.twiceSpin)

-- @@ Proof
lemma occ_bound (w : World) (hf : w.fraction = 1) (hm : w.massEV ≤ 1e-20)
    (hl : 3e18 ≤ deBroglie w) : 1e80 ≤ cellOccupancy w := by
  have hn : 1e34 ≤ numberDensity w := by
    unfold numberDensity rhoDM_eV
    rw [hf, le_div_iff₀ w.massEV_pos]
    linarith
  have hl3 : (3e18:ℝ) ^ 3 ≤ deBroglie w ^ 3 := by gcongr
  unfold cellOccupancy
  calc (1e80:ℝ) ≤ 1e34 * (3e18) ^ 3 := by norm_num
    _ ≤ numberDensity w * deBroglie w ^ 3 :=
        mul_le_mul hn hl3 (by positivity) (by linarith)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨hE, hf, ⟨_, hm⟩, hl, _⟩ := h
  exact ⟨occ_bound w hf hm (le_trans (by unfold kpc; norm_num) hl), fun _ => hE⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro hR
  have h1 := hR.1
  norm_num [cellOccupancy, numberDensity] at h1

/-- A spin-1/2 fermion of mass 1e-22 eV making up all dark matter. -/
def fermionWorld : World :=
  ⟨1, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩

lemma fermion_lambda : 3e18 ≤ deBroglie fermionWorld := by
  unfold deBroglie fermionWorld
  dsimp only
  unfold hbar cLight eV
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [Real.pi_gt_three]

theorem fermion_fails : ¬ Result fermionWorld := by
  intro hR
  have hocc := occ_bound fermionWorld rfl
    (by show (1e-22:ℝ) ≤ 1e-20; norm_num) fermion_lambda
  have hs : fermionWorld.twiceSpin = 1 := rfl
  have h2 := hR.2 (by rw [hs]; push_cast; linarith)
  rw [hs] at h2
  exact absurd h2 (by decide)
