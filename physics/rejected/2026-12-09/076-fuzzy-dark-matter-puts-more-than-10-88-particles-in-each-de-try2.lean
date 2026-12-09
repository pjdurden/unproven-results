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
/-- Mean number of dark-matter particles of this species inside one
    de Broglie cube λ³, in a region of total dark-matter mass density
    ρ (kg/m³): N = (fraction · ρ / m) · λ³ with m = massEV · eV / c². -/
def occupancy (w : World) (ρ : ℝ) : ℝ :=
  w.fraction * ρ * deBroglie w ^ 3 * cLight ^ 2 / (w.massEV * eV)

/-- In any region with dark-matter density at least 1e-22 kg/m³, each
    de Broglie volume holds at least 1e88 particles. -/
def Result (w : World) : Prop :=
  ∀ ρ : ℝ, 1e-22 ≤ ρ → 1e88 ≤ occupancy w ρ

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h ρ hρ
  obtain ⟨_, hf, ⟨_, hm⟩, ⟨hl, _⟩⟩ := h
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hpos : 0 < w.massEV * eV := mul_pos w.massEV_pos heV
  have hk : (0:ℝ) < kpc / 10 := by unfold kpc; norm_num
  have hL3 : (kpc / 10) ^ 3 ≤ deBroglie w ^ 3 := pow_le_pow_left₀ hk.le hl 3
  have hρ0 : (0:ℝ) ≤ ρ := le_trans (by norm_num) hρ
  unfold occupancy
  rw [hf, le_div_iff₀ hpos]
  have h1 : 1e88 * (w.massEV * eV) ≤ 1e88 * (1e-20 * eV) := by
    have := mul_le_mul_of_nonneg_right hm heV.le
    linarith
  have h2 : 1e-22 * (kpc / 10) ^ 3 ≤ 1 * ρ * deBroglie w ^ 3 := by
    rw [one_mul]
    calc (1e-22:ℝ) * (kpc / 10) ^ 3 ≤ ρ * (kpc / 10) ^ 3 :=
          mul_le_mul_of_nonneg_right hρ (pow_pos hk 3).le
      _ ≤ ρ * deBroglie w ^ 3 := mul_le_mul_of_nonneg_left hL3 hρ0
  have h2' : 1e-22 * (kpc / 10) ^ 3 * cLight ^ 2
      ≤ 1 * ρ * deBroglie w ^ 3 * cLight ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (by unfold cLight; norm_num)
  have h3 : (1e88:ℝ) * (1e-20 * eV) ≤ 1e-22 * (kpc / 10) ^ 3 * cLight ^ 2 := by
    unfold eV cLight kpc; norm_num
  linarith

/-- A 1 GeV particle making up all dark matter, moving at 200 km/s. -/
def wimp : World :=
  ⟨0, 1e9, by norm_num, 1, by norm_num, by norm_num,
    2e5, by norm_num, by norm_num [cLight]⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wimp, fun h => ?_⟩
  have hm : wimp.massEV = 1e9 := rfl
  have hv : wimp.vHalo = 2e5 := rfl
  have hf : wimp.fraction = 1 := rfl
  have hlam0 : 0 ≤ deBroglie wimp := by
    unfold deBroglie
    rw [hm, hv]
    unfold hbar cLight eV
    positivity
  have hlam : deBroglie wimp ≤ 1e-11 := by
    unfold deBroglie
    rw [hm, hv]
    unfold hbar cLight eV
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h3 : deBroglie wimp ^ 3 ≤ (1e-11) ^ 3 := pow_le_pow_left₀ hlam0 hlam 3
  have hR := h 1e-22 le_rfl
  unfold occupancy at hR
  rw [hf, hm, le_div_iff₀ (by unfold eV; norm_num)] at hR
  have h4 : 1 * 1e-22 * deBroglie wimp ^ 3 * cLight ^ 2
      ≤ 1 * 1e-22 * (1e-11) ^ 3 * cLight ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by unfold cLight; norm_num)
  have hc : (1:ℝ) * 1e-22 * (1e-11) ^ 3 * cLight ^ 2 < 1e88 * (1e9 * eV) := by
    unfold cLight eV; norm_num
  linarith
