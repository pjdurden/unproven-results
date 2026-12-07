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
/-- Coherence time of the dark-matter wave: time to cross one de Broglie
    wavelength at the halo speed (seconds). -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- The local dark-matter wave stays coherent for at least 2e12 s (about 63,000 years). -/
def Result (w : World) : Prop := 2e12 ≤ coherenceTime w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, ⟨hm1, _⟩, ⟨hL1, _⟩⟩ := h
  unfold Result coherenceTime
  have hv := w.vHalo_pos
  have hm := w.massEV_pos
  have heV : (0 : ℝ) < eV := by unfold eV; norm_num
  have hk : (0 : ℝ) < kpc / 10 := by unfold kpc; norm_num
  have hLpos : 0 < deBroglie w := lt_of_lt_of_le hk hL1
  have hne : w.massEV * eV * w.vHalo ≠ 0 := (mul_pos (mul_pos hm heV) hv).ne'
  have key : deBroglie w * (w.massEV * eV * w.vHalo)
      = 2 * Real.pi * hbar * cLight ^ 2 := by
    unfold deBroglie
    first
      | exact div_mul_cancel₀ _ hne
      | field_simp
  have hmeL : 0 < w.massEV * eV * deBroglie w := mul_pos (mul_pos hm heV) hLpos
  rw [le_div_iff₀ hv]
  have hmain : 2e12 * w.vHalo * (w.massEV * eV * deBroglie w)
      ≤ deBroglie w * (w.massEV * eV * deBroglie w) := by
    have hrw : 2e12 * w.vHalo * (w.massEV * eV * deBroglie w)
        = 2e12 * (deBroglie w * (w.massEV * eV * w.vHalo)) := by ring
    rw [hrw, key]
    have hh : (0 : ℝ) < hbar * cLight ^ 2 := by unfold hbar cLight; norm_num
    calc 2e12 * (2 * Real.pi * hbar * cLight ^ 2)
        ≤ 2e12 * (2 * 4 * hbar * cLight ^ 2) := by
          nlinarith [Real.pi_le_four]
      _ ≤ (kpc / 10) * (1e-22 * eV * (kpc / 10)) := by
          unfold hbar cLight kpc eV; norm_num
      _ ≤ deBroglie w * (w.massEV * eV * deBroglie w) := by
          have h0 : (0 : ℝ) ≤ 1e-22 * eV * (kpc / 10) := by
            unfold eV kpc; norm_num
          apply mul_le_mul hL1 _ h0 hLpos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right hm1 heV.le) hL1 hk.le
            (mul_pos hm heV).le
  first
    | exact le_of_mul_le_mul_right hmain hmeL
    | nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  unfold Result coherenceTime deBroglie at h
  dsimp only at h
  unfold hbar cLight eV at h
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
  nlinarith [Real.pi_le_four]
