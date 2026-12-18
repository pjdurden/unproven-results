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
/-- Coherence time of the halo wave, in seconds: the time a particle takes
    to cross one de Broglie wavelength. Interference granules in a wave
    dark-matter halo reshuffle on this timescale. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- The coherence time is at least 2e12 s (about 63,000 years),
    whatever the halo velocity. -/
def Result (w : World) : Prop := 2e12 ≤ coherenceTime w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, ⟨hm, _⟩, ⟨hL, _⟩⟩ := h
  have hm0 : 0 < w.massEV := w.massEV_pos
  have hv0 : 0 < w.vHalo := w.vHalo_pos
  have heV : (0:ℝ) < eV := by norm_num [eV]
  have hmne : w.massEV ≠ 0 := hm0.ne'
  have hvne : w.vHalo ≠ 0 := hv0.ne'
  have heVne : eV ≠ 0 := heV.ne'
  have ha : (0:ℝ) < kpc / 10 := by norm_num [kpc]
  have hLpos : 0 < deBroglie w := lt_of_lt_of_le ha hL
  have hne : w.massEV * eV * w.vHalo ≠ 0 := mul_ne_zero (mul_ne_zero hmne heVne) hvne
  have hK : deBroglie w * (w.massEV * eV * w.vHalo)
      = 2 * Real.pi * hbar * cLight ^ 2 := by
    unfold deBroglie
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
  unfold Result coherenceTime
  rw [le_div_iff₀ hv0]
  by_contra hcon
  push_neg at hcon
  have hP : 0 < deBroglie w * w.massEV * eV := mul_pos (mul_pos hLpos hm0) heV
  have h4 := mul_lt_mul_of_pos_right hcon hP
  have e : 2e12 * w.vHalo * (deBroglie w * w.massEV * eV)
      = 2e12 * (2 * Real.pi * hbar * cLight ^ 2) := by
    rw [← hK]; ring
  have h5 : deBroglie w * deBroglie w * w.massEV * eV
      = deBroglie w * (deBroglie w * w.massEV * eV) := by ring
  have h1 : kpc / 10 * (kpc / 10) ≤ deBroglie w * deBroglie w :=
    mul_self_le_mul_self ha.le hL
  have h2 : kpc / 10 * (kpc / 10) * 1e-22 ≤ deBroglie w * deBroglie w * w.massEV :=
    mul_le_mul h1 hm (by norm_num) (mul_self_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right h2 heV.le
  have hnum : 2e12 * (2 * Real.pi * hbar * cLight ^ 2)
      ≤ kpc / 10 * (kpc / 10) * 1e-22 * eV := by
    unfold kpc hbar cLight eV
    nlinarith [Real.pi_le_four]
  linarith [h4, e, h5, h3, hnum]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  unfold Result coherenceTime deBroglie at h
  dsimp only at h
  unfold hbar cLight eV at h
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
  nlinarith [Real.pi_le_four]
