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
/-- Frequency (Hz) at which the dark-matter field oscillates in time:
    rest energy over Planck's constant, f = m c² / (2πħ). -/
def fieldFreq (w : World) : ℝ :=
  w.massEV * eV / (2 * Real.pi * hbar)

/-- Coherence time (s): time for halo particles to cross one de Broglie
    wavelength, after which the interference pattern is reshuffled. -/
def coherenceTime (w : World) : ℝ :=
  deBroglie w / w.vHalo

/-- Number of field oscillations within one coherence time
    (the quality factor of the dark-matter signal). -/
def qualityFactor (w : World) : ℝ :=
  coherenceTime w * fieldFreq w

/-- The field rings for at least 3e4 cycles per coherence time, and the
    coherence time is at least 1.5e12 seconds. -/
def Result (w : World) : Prop :=
  3e4 ≤ qualityFactor w ∧ 1.5e12 ≤ coherenceTime w

-- @@ Proof
lemma eV_pos' : (0:ℝ) < eV := by norm_num [eV]
lemma hbar_pos' : (0:ℝ) < hbar := by norm_num [hbar]
lemma cLight_pos' : (0:ℝ) < cLight := by norm_num [cLight]

lemma deBroglie_mul (w : World) :
    deBroglie w * (w.massEV * eV * w.vHalo) = 2 * Real.pi * hbar * cLight ^ 2 := by
  have h : w.massEV * eV * w.vHalo ≠ 0 :=
    (mul_pos (mul_pos w.massEV_pos eV_pos') w.vHalo_pos).ne'
  unfold deBroglie
  rw [div_mul_eq_mul_div, mul_div_assoc, div_self h, mul_one]

lemma core (L m v p : ℝ) (hv : 0 < v) (hm : 1e-22 ≤ m) (hL : kpc / 10 ≤ L)
    (hp0 : 0 < p) (hp : p ≤ 4)
    (hkey : L * (m * eV * v) = 2 * p * hbar * cLight ^ 2) :
    3e4 ≤ L / v * (m * eV / (2 * p * hbar)) ∧ 1.5e12 ≤ L / v := by
  have he : (0:ℝ) < eV := eV_pos'
  have hh : (0:ℝ) < hbar := hbar_pos'
  have hc : (0:ℝ) < cLight := cLight_pos'
  have hk0 : (0:ℝ) < kpc / 10 := by norm_num [kpc]
  have hL0 : 0 < L := lt_of_lt_of_le hk0 hL
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hP : 0 < L * (m * eV) := mul_pos hL0 (mul_pos hm0 he)
  have hE0 : (0:ℝ) ≤ 1e-22 * eV := (mul_pos (by norm_num) he).le
  have hA0 : (0:ℝ) ≤ kpc / 10 * (1e-22 * eV) := (mul_pos hk0 (mul_pos (by norm_num) he)).le
  have hA : kpc / 10 * (1e-22 * eV) ≤ L * (m * eV) :=
    mul_le_mul hL (mul_le_mul_of_nonneg_right hm he.le) hE0 hL0.le
  have hQ : 2 * p * hbar ≤ 2 * 4 * hbar :=
    mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) * p ≤ 2 * 4) hh.le
  have hK : 2 * p * hbar * cLight ^ 2 ≤ 2 * 4 * hbar * cLight ^ 2 :=
    mul_le_mul_of_nonneg_right hQ (pow_pos hc 2).le
  constructor
  · have hden : 0 < v * (2 * p * hbar) := mul_pos hv (mul_pos (mul_pos two_pos hp0) hh)
    rw [div_mul_div_comm, le_div_iff₀ hden]
    by_contra hcon
    push_neg at hcon
    have h3 := mul_lt_mul_of_pos_right hcon hP
    have e1 : 3e4 * (v * (2 * p * hbar)) * (L * (m * eV))
        = 3e4 * (2 * p * hbar * (L * (m * eV * v))) := by ring
    rw [e1, hkey] at h3
    have hQK : 2 * p * hbar * (2 * p * hbar * cLight ^ 2)
        ≤ 2 * 4 * hbar * (2 * 4 * hbar * cLight ^ 2) :=
      mul_le_mul hQ hK
        (mul_pos (mul_pos (mul_pos two_pos hp0) hh) (pow_pos hc 2)).le
        (mul_pos (by norm_num) hh).le
    have hAA : kpc / 10 * (1e-22 * eV) * (kpc / 10 * (1e-22 * eV))
        ≤ L * (m * eV) * (L * (m * eV)) :=
      mul_le_mul hA hA hA0 hP.le
    have num : 3e4 * (2 * 4 * hbar * (2 * 4 * hbar * cLight ^ 2))
        ≤ kpc / 10 * (1e-22 * eV) * (kpc / 10 * (1e-22 * eV)) := by
      norm_num [hbar, cLight, kpc, eV]
    linarith
  · rw [le_div_iff₀ hv]
    by_contra hcon
    push_neg at hcon
    have h3 := mul_lt_mul_of_pos_right hcon hP
    have e1 : 1.5e12 * v * (L * (m * eV)) = 1.5e12 * (L * (m * eV * v)) := by ring
    rw [e1, hkey] at h3
    have e2 : kpc / 10 * (kpc / 10 * (1e-22 * eV)) ≤ L * (L * (m * eV)) :=
      mul_le_mul hL hA hA0 hL0.le
    have num : 1.5e12 * (2 * 4 * hbar * cLight ^ 2)
        ≤ kpc / 10 * (kpc / 10 * (1e-22 * eV)) := by
      norm_num [hbar, cLight, kpc, eV]
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨_, _, ⟨hm, _⟩, ⟨hL, _⟩⟩ := h
  have key := deBroglie_mul w
  have hv := w.vHalo_pos
  unfold Result qualityFactor coherenceTime fieldFreq
  exact core (deBroglie w) w.massEV w.vHalo Real.pi hv hm hL
    Real.pi_pos Real.pi_le_four key

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    2e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h2 := h.2
  unfold coherenceTime deBroglie at h2
  dsimp only at h2
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num [eV])] at h2
  norm_num [hbar, cLight, eV] at h2
  nlinarith [Real.pi_le_four, Real.pi_pos]
