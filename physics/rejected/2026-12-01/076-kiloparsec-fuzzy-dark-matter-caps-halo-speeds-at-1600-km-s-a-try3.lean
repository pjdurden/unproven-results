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
/-- Coherence (crossing) time of the dark-matter wave pattern: the time for
    particles at the halo speed to cross one de Broglie wavelength, in seconds. -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Halo speeds are at most 1600 km/s, and the wave pattern stays coherent
    for at least 1.9e12 s (about 60,000 years). -/
def Result (w : World) : Prop :=
  w.vHalo ≤ 1.6e6 ∧ 1.9e12 ≤ coherenceTime w

-- @@ Proof
lemma twoPiHbarC2_le : 2 * Real.pi * hbar * cLight ^ 2 ≤ 7.6e-17 := by
  have e : 2 * Real.pi * hbar * cLight ^ 2 = Real.pi * (2 * hbar * cLight ^ 2) := by ring
  have hc : (0:ℝ) ≤ 2 * hbar * cLight ^ 2 := by unfold hbar cLight; norm_num
  rw [e]
  calc Real.pi * (2 * hbar * cLight ^ 2) ≤ 4 * (2 * hbar * cLight ^ 2) :=
        mul_le_mul_of_nonneg_right Real.pi_le_four hc
    _ ≤ 7.6e-17 := by unfold hbar cLight; norm_num

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, ⟨hm, _⟩, ⟨hl, _⟩⟩ := h
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hk : (0:ℝ) < kpc / 10 := by unfold kpc; norm_num
  have hLpos : 0 < deBroglie w := lt_of_lt_of_le hk hl
  have hden : 0 < w.massEV * eV * w.vHalo :=
    mul_pos (mul_pos w.massEV_pos heV) w.vHalo_pos
  have hid : deBroglie w * (w.massEV * eV * w.vHalo)
      = 2 * Real.pi * hbar * cLight ^ 2 :=
    (eq_div_iff hden.ne').mp (by rw [deBroglie])
  have hA : kpc / 10 * 1e-22 ≤ deBroglie w * w.massEV :=
    mul_le_mul hl hm (by norm_num) hLpos.le
  have hAe : 0 < deBroglie w * w.massEV * eV :=
    mul_pos (mul_pos hLpos w.massEV_pos) heV
  have hv_eq : w.vHalo
      = 2 * Real.pi * hbar * cLight ^ 2 / (deBroglie w * w.massEV * eV) := by
    rw [eq_div_iff hAe.ne', ← hid]
    ring
  have hX := twoPiHbarC2_le
  unfold Result coherenceTime
  refine ⟨?_, ?_⟩
  · rw [hv_eq, div_le_iff₀ hAe]
    calc 2 * Real.pi * hbar * cLight ^ 2 ≤ 7.6e-17 := hX
      _ ≤ 1.6e6 * (kpc / 10 * 1e-22 * eV) := by unfold kpc eV; norm_num
      _ ≤ 1.6e6 * (deBroglie w * w.massEV * eV) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA heV.le) (by norm_num)
  · rw [le_div_iff₀ w.vHalo_pos, hv_eq, ← mul_div_assoc, div_le_iff₀ hAe]
    calc (1.9e12 : ℝ) * (2 * Real.pi * hbar * cLight ^ 2) ≤ 1.9e12 * 7.6e-17 :=
          mul_le_mul_of_nonneg_left hX (by norm_num)
      _ ≤ kpc / 10 * (kpc / 10 * 1e-22 * eV) := by unfold kpc eV; norm_num
      _ ≤ deBroglie w * (deBroglie w * w.massEV * eV) :=
          mul_le_mul hl (mul_le_mul_of_nonneg_right hA heV.le)
            (by unfold kpc eV; norm_num) hLpos.le

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    2e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h.1
  dsimp only at h1
  norm_num at h1
