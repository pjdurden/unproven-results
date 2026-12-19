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
/-- Kinetic energy per particle, (1/2) m v², expressed in eV
    (with m = massEV · eV / c²). -/
def kineticEV (w : World) : ℝ := w.massEV * w.vHalo ^ 2 / (2 * cLight ^ 2)

/-- Halo speeds lie between 100 m/s and 1600 km/s, and each particle
    carries at most 2e-27 eV of kinetic energy. -/
def Result (w : World) : Prop :=
  (100 ≤ w.vHalo ∧ w.vHalo ≤ 1.6e6) ∧ kineticEV w ≤ 2e-27

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, ⟨hm1, hm2⟩, hL1, hL2⟩ := h
  have hm := w.massEV_pos
  have hv := w.vHalo_pos
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hpos : 0 < w.massEV * eV * w.vHalo := mul_pos (mul_pos hm heV) hv
  unfold deBroglie at hL1 hL2
  rw [le_div_iff₀ hpos] at hL1
  rw [div_le_iff₀ hpos] at hL2
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_le_four
  unfold kpc hbar cLight eV at hL1 hL2
  have hp1 : w.massEV * w.vHalo ≤ 1.54e-16 := by
    first | linarith | nlinarith
  have hp2 : 1.15e-18 ≤ w.massEV * w.vHalo := by
    first | linarith | nlinarith
  have h1 : 1e-22 * w.vHalo ≤ w.massEV * w.vHalo :=
    mul_le_mul_of_nonneg_right hm1 hv.le
  have h2 : w.massEV * w.vHalo ≤ 1e-20 * w.vHalo :=
    mul_le_mul_of_nonneg_right hm2 hv.le
  have hvle : w.vHalo ≤ 1.54e6 := by linarith
  have hvge : 115 ≤ w.vHalo := by linarith
  have hpnn : 0 ≤ w.massEV * w.vHalo := (mul_pos hm hv).le
  have h3 : w.massEV * w.vHalo * w.vHalo ≤ w.massEV * w.vHalo * 1.54e6 :=
    mul_le_mul_of_nonneg_left hvle hpnn
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  unfold kineticEV
  rw [div_le_iff₀ (by unfold cLight; positivity)]
  unfold cLight
  first | linarith | nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    1, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h.1.1
  dsimp only at h1
  norm_num at h1
