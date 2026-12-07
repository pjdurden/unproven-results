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
/-- Local dark-matter energy density near the Sun, 0.3 GeV/cm³, in eV per m³. -/
def rhoLocal : ℝ := 3e14

/-- Mean number of quanta of the species inside one cube whose side is the
    halo de Broglie wavelength, at the local dark-matter density
    (number density = fraction · ρ / (m c²), both in eV units). -/
def occ (w : World) : ℝ :=
  w.fraction * rhoLocal / w.massEV * deBroglie w ^ 3

/-- More than 10^88 dark-matter quanta share each de Broglie volume near the Sun. -/
def Result (w : World) : Prop :=
  (1e88 : ℝ) ≤ occ w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨_, hf, ⟨_, hm⟩, hl, _⟩ := h
  unfold Result occ
  rw [hf, one_mul]
  have hk : (3e18 : ℝ) ≤ kpc / 10 := by unfold kpc; norm_num
  have hL : (3e18 : ℝ) ≤ deBroglie w := le_trans hk hl
  have hL3 : (2.7e55 : ℝ) ≤ deBroglie w ^ 3 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3e18) hL 3
    have h2 : (2.7e55 : ℝ) ≤ (3e18 : ℝ) ^ 3 := by norm_num
    linarith
  have hn : (3e34 : ℝ) ≤ rhoLocal / w.massEV := by
    unfold rhoLocal
    rw [le_div_iff₀ w.massEV_pos]
    linarith
  calc (1e88 : ℝ) ≤ 3e34 * 2.7e55 := by norm_num
    _ ≤ rhoLocal / w.massEV * deBroglie w ^ 3 :=
      mul_le_mul hn hL3 (by norm_num) (le_trans (by norm_num) hn)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 0, le_refl _, by norm_num,
    1, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  unfold Result occ at h
  norm_num at h
