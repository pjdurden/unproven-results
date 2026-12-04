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
/-- Compton period of the field oscillation, 2πħ/(m c²), in seconds. -/
def comptonPeriod (w : World) : ℝ :=
  2 * Real.pi * hbar / (w.massEV * eV)

/-- Granule coherence time: time to cross one de Broglie wavelength, in seconds. -/
def coherenceTime (w : World) : ℝ :=
  deBroglie w / w.vHalo

def Result (w : World) : Prop :=
  3e4 * comptonPeriod w ≤ coherenceTime w

-- @@ Proof
lemma key (m v p : ℝ) (hm : 1e-22 ≤ m) (hv : 0 < v) (hp0 : 0 < p) (hp : p ≤ 4)
    (hl : kpc / 10 ≤ 2 * p * hbar * cLight ^ 2 / (m * eV * v)) :
    3e4 * (2 * p * hbar / (m * eV)) ≤ 2 * p * hbar * cLight ^ 2 / (m * eV * v) / v := by
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have heV : (0:ℝ) < eV := by norm_num [eV]
  have hkpc : (0:ℝ) < kpc / 10 := by norm_num [kpc]
  have hh : (0:ℝ) < hbar := by norm_num [hbar]
  have hc : (0:ℝ) < cLight := by norm_num [cLight]
  have hK : 0 < m * eV := mul_pos hm0 heV
  have hKv : 0 < m * eV * v := mul_pos hK hv
  have hl' : kpc / 10 * (m * eV * v) ≤ 2 * p * hbar * cLight ^ 2 :=
    (le_div_iff₀ hKv).mp hl
  have h1 : kpc / 10 * (1e-22 * eV * v) ≤ kpc / 10 * (m * eV * v) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm heV.le) hv.le) hkpc.le
  have hX : 0 < hbar * cLight ^ 2 := mul_pos hh (pow_pos hc 2)
  have h2 : 2 * p * hbar * cLight ^ 2 ≤ 8 * hbar * cLight ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hp hX.le]
  have hvb : v ≤ 1.54e6 := by
    have h3 : kpc / 10 * (1e-22 * eV * v) ≤ 8 * hbar * cLight ^ 2 :=
      le_trans h1 (le_trans hl' h2)
    norm_num [kpc, eV, hbar, cLight] at h3 ⊢ <;> linarith
  have hvv : 3e4 * (v * v) ≤ cLight ^ 2 := by
    have hsq : v * v ≤ 1.54e6 * 1.54e6 := mul_le_mul hvb hvb hv.le (by norm_num)
    have hc2 : cLight ^ 2 = 89875517873681764 := by norm_num [cLight]
    rw [hc2]
    nlinarith [hsq]
  have hP : 0 < 2 * p * hbar := mul_pos (mul_pos two_pos hp0) hh
  rw [div_div, le_div_iff₀ (mul_pos hKv hv)]
  calc 3e4 * (2 * p * hbar / (m * eV)) * (m * eV * v * v)
      = 2 * p * hbar * (3e4 * (v * v)) * ((m * eV) / (m * eV)) := by ring
    _ = 2 * p * hbar * (3e4 * (v * v)) := by rw [div_self hK.ne', mul_one]
    _ ≤ 2 * p * hbar * cLight ^ 2 := mul_le_mul_of_nonneg_left hvv hP.le

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨_, _, ⟨hm1, _⟩, ⟨hl, _⟩⟩ := h
  exact key w.massEV w.vHalo Real.pi hm1 w.vHalo_pos Real.pi_pos Real.pi_le_four hl

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  unfold Result coherenceTime comptonPeriod deBroglie at h
  norm_num [hbar, eV, cLight] at h <;> nlinarith [Real.pi_pos]
