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
/-- Time for a halo particle to cross one de Broglie wavelength, λ / v, in seconds.
    It sets the timescale on which the wave interference pattern of the halo changes. -/
def coherenceTime (w : World) : ℝ :=
  deBroglie w / w.vHalo

/-- The de Broglie crossing time is at least 2e12 s (about 63,000 years). -/
def Result (w : World) : Prop :=
  2e12 ≤ coherenceTime w

-- @@ Proof
lemma deBroglie_mul (w : World) :
    deBroglie w * (w.massEV * eV * w.vHalo) = 2 * Real.pi * hbar * cLight ^ 2 := by
  have he : 0 < eV := by unfold eV; norm_num
  have hne : w.massEV * eV * w.vHalo ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos w.massEV_pos he) w.vHalo_pos)
  unfold deBroglie
  rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨_, _, ⟨hm1, _⟩, ⟨hl1, _⟩⟩ := h
  unfold Result coherenceTime
  have hv := w.vHalo_pos
  have hm := w.massEV_pos
  have he : 0 < eV := by unfold eV; norm_num
  have hk : 0 < kpc / 10 := by unfold kpc; norm_num
  have hL0 : 0 < deBroglie w := lt_of_lt_of_le hk hl1
  have hkey := deBroglie_mul w
  rw [le_div_iff₀ hv]
  have hpos : 0 < hbar * cLight ^ 2 := by unfold hbar cLight; norm_num
  have hpi := Real.pi_le_four
  have hA : 2e12 * (2 * Real.pi * hbar * cLight ^ 2)
      ≤ 2e12 * (2 * 4 * hbar * cLight ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hpi hpos.le]
  have hB : (kpc / 10) * (kpc / 10) * (1e-22 * eV)
      ≤ deBroglie w * deBroglie w * (w.massEV * eV) := by
    apply mul_le_mul (mul_le_mul hl1 hl1 hk.le hL0.le)
      (mul_le_mul_of_nonneg_right hm1 he.le)
      (by unfold eV; norm_num) (mul_self_nonneg _)
  have hC : 2e12 * (2 * 4 * hbar * cLight ^ 2)
      ≤ (kpc / 10) * (kpc / 10) * (1e-22 * eV) := by
    unfold hbar cLight kpc eV; norm_num
  have h1 : 2e12 * (2 * Real.pi * hbar * cLight ^ 2)
      ≤ deBroglie w * deBroglie w * (w.massEV * eV) := by
    linarith
  have hp : 0 < deBroglie w * (w.massEV * eV) := mul_pos hL0 (mul_pos hm he)
  refine le_of_mul_le_mul_left ?_ hp
  calc deBroglie w * (w.massEV * eV) * (2e12 * w.vHalo)
        = 2e12 * (deBroglie w * (w.massEV * eV * w.vHalo)) := by ring
    _ = 2e12 * (2 * Real.pi * hbar * cLight ^ 2) := by rw [hkey]
    _ ≤ deBroglie w * deBroglie w * (w.massEV * eV) := h1
    _ = deBroglie w * (w.massEV * eV) * deBroglie w := by ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  unfold Result coherenceTime deBroglie hbar cLight eV at h
  dsimp only at h
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
  nlinarith [Real.pi_le_four, Real.pi_pos]
