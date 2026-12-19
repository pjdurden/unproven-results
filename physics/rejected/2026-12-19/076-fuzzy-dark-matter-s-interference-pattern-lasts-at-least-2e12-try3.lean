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
/-- Coherence time of the dark-matter wave in a halo: the de Broglie
    wavelength divided by the halo speed (seconds). It is the time for
    the interference (granule) pattern to rearrange. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- The halo's wave pattern stays coherent for at least 2e12 s
    (more than 60,000 years). -/
def Result (w : World) : Prop := 2e12 ≤ coherenceTime w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, ⟨hm, _⟩, ⟨hl, _⟩⟩ := h
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hkpc : (0:ℝ) < kpc := by unfold kpc; norm_num
  have hv := w.vHalo_pos
  have hm0 := w.massEV_pos
  have hden : 0 < w.massEV * eV * w.vHalo := mul_pos (mul_pos hm0 heV) hv
  have hkey : deBroglie w * (w.massEV * eV * w.vHalo)
      = 2 * Real.pi * hbar * cLight ^ 2 := by
    unfold deBroglie
    exact div_mul_cancel₀ _ hden.ne'
  have hk10 : (0:ℝ) < kpc / 10 := div_pos hkpc (by norm_num)
  have hL0 : 0 < deBroglie w := lt_of_lt_of_le hk10 hl
  have hnum : 2e12 * (2 * Real.pi * hbar * cLight ^ 2)
      ≤ (kpc / 10) * (kpc / 10) * 1e-22 * eV := by
    unfold hbar cLight kpc eV
    nlinarith [Real.pi_le_four]
  have hstep : (kpc / 10) * (kpc / 10) * 1e-22 * eV
      ≤ deBroglie w * deBroglie w * w.massEV * eV := by
    have hsq := mul_self_le_mul_self hk10.le hl
    have h2 : (kpc / 10) * (kpc / 10) * 1e-22
        ≤ deBroglie w * deBroglie w * w.massEV :=
      mul_le_mul hsq hm (by norm_num) (mul_self_nonneg _)
    exact mul_le_mul_of_nonneg_right h2 heV.le
  have hP : 0 < deBroglie w * w.massEV * eV := mul_pos (mul_pos hL0 hm0) heV
  have hfin : 2e12 * w.vHalo * (deBroglie w * w.massEV * eV)
      ≤ deBroglie w * (deBroglie w * w.massEV * eV) := by
    have e1 : 2e12 * w.vHalo * (deBroglie w * w.massEV * eV)
        = 2e12 * (deBroglie w * (w.massEV * eV * w.vHalo)) := by ring
    have e2 : deBroglie w * (deBroglie w * w.massEV * eV)
        = deBroglie w * deBroglie w * w.massEV * eV := by ring
    rw [e1, e2, hkey]
    linarith
  have h3 : 2e12 * w.vHalo ≤ deBroglie w := le_of_mul_le_mul_right hfin hP
  unfold Result coherenceTime
  rw [le_div_iff₀ hv]
  exact h3

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  unfold Result coherenceTime deBroglie
  dsimp only
  rw [not_le, div_lt_iff₀ (by norm_num), div_lt_iff₀ (by unfold eV; norm_num)]
  unfold hbar cLight eV
  nlinarith [Real.pi_le_four]
