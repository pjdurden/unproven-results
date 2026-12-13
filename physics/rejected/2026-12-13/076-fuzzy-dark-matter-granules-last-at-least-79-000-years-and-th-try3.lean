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
/-- Coherence time of the halo wave: time to cross one de Broglie wavelength (s). -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Halo granules persist at least 2.5e12 s (about 79,000 years), and
    (c/v)², the number of coherent field oscillations per coherence time, is at least 6e4. -/
def Result (w : World) : Prop :=
  (2.5e12 : ℝ) ≤ coherenceTime w ∧ (6e4 : ℝ) ≤ (cLight / w.vHalo) ^ 2

-- @@ Proof
lemma eV_pos : (0:ℝ) < eV := by norm_num [eV]

lemma key (w : World) :
    deBroglie w * (w.massEV * eV * w.vHalo) = 2 * Real.pi * hbar * cLight ^ 2 := by
  have hd : 0 < w.massEV * eV * w.vHalo :=
    mul_pos (mul_pos w.massEV_pos eV_pos) w.vHalo_pos
  unfold deBroglie
  exact div_mul_cancel₀ _ hd.ne'

lemma coh (w : World) (hm : 1e-22 ≤ w.massEV) (hL : kpc / 10 ≤ deBroglie w) :
    (2.5e12 : ℝ) ≤ deBroglie w / w.vHalo := by
  have hv := w.vHalo_pos
  have hm0 := w.massEV_pos
  have he := eV_pos
  have hk : (0:ℝ) < kpc / 10 := by norm_num [kpc]
  have hA := key w
  have hL0 : 0 < deBroglie w := lt_of_lt_of_le hk hL
  rw [le_div_iff₀ hv]
  have h1 : kpc / 10 * (kpc / 10) ≤ deBroglie w * deBroglie w :=
    mul_le_mul hL hL hk.le hL0.le
  have h2 : kpc / 10 * (kpc / 10) * 1e-22 ≤ deBroglie w * deBroglie w * w.massEV :=
    mul_le_mul h1 hm (by norm_num) (by positivity)
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpos : 0 < hbar * cLight ^ 2 := by norm_num [hbar, cLight]
  have hnum : (2.5e12 : ℝ) * (2 * 3.1416 * hbar * cLight ^ 2)
      ≤ kpc / 10 * (kpc / 10) * 1e-22 * eV := by
    norm_num [hbar, cLight, kpc, eV]
  have hmeL : 0 < w.massEV * eV * deBroglie w := by positivity
  have hmain : 2.5e12 * w.vHalo * (w.massEV * eV * deBroglie w)
      ≤ deBroglie w * (w.massEV * eV * deBroglie w) := by
    have e1 : 2.5e12 * w.vHalo * (w.massEV * eV * deBroglie w)
        = 2.5e12 * (deBroglie w * (w.massEV * eV * w.vHalo)) := by ring
    have e2 : deBroglie w * (w.massEV * eV * deBroglie w)
        = deBroglie w * deBroglie w * w.massEV * eV := by ring
    rw [e1, e2, hA]
    have h3 : (2.5e12 : ℝ) * (2 * Real.pi * hbar * cLight ^ 2)
        ≤ 2.5e12 * (2 * 3.1416 * hbar * cLight ^ 2) := by
      nlinarith [mul_lt_mul_of_pos_right hpi hpos]
    have h4 : kpc / 10 * (kpc / 10) * 1e-22 * eV
        ≤ deBroglie w * deBroglie w * w.massEV * eV :=
      mul_le_mul_of_nonneg_right h2 he.le
    linarith
  exact le_of_mul_le_mul_right hmain hmeL

lemma speed (w : World) (hm : 1e-22 ≤ w.massEV) (hL : kpc / 10 ≤ deBroglie w) :
    w.vHalo ≤ 1.21e6 := by
  have hv := w.vHalo_pos
  have he := eV_pos
  have hk : (0:ℝ) < kpc / 10 := by norm_num [kpc]
  have hA := key w
  have hL0 : 0 < deBroglie w := lt_of_lt_of_le hk hL
  have h1 : kpc / 10 * 1e-22 ≤ deBroglie w * w.massEV :=
    mul_le_mul hL hm (by norm_num) hL0.le
  have hc : 0 < kpc / 10 * 1e-22 * eV := by norm_num [kpc, eV]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpos : 0 < hbar * cLight ^ 2 := by norm_num [hbar, cLight]
  have hnum : (2 * 3.1416 * hbar * cLight ^ 2 : ℝ) ≤ 1.21e6 * (kpc / 10 * 1e-22 * eV) := by
    norm_num [hbar, cLight, kpc, eV]
  have hmain : w.vHalo * (kpc / 10 * 1e-22 * eV) ≤ 1.21e6 * (kpc / 10 * 1e-22 * eV) := by
    have h2 : w.vHalo * (kpc / 10 * 1e-22 * eV)
        ≤ w.vHalo * (deBroglie w * w.massEV * eV) := by
      apply mul_le_mul_of_nonneg_left _ hv.le
      exact mul_le_mul_of_nonneg_right h1 he.le
    have e : w.vHalo * (deBroglie w * w.massEV * eV)
        = deBroglie w * (w.massEV * eV * w.vHalo) := by ring
    rw [e, hA] at h2
    have h3 : (2 * Real.pi * hbar * cLight ^ 2 : ℝ) ≤ 2 * 3.1416 * hbar * cLight ^ 2 := by
      nlinarith [mul_lt_mul_of_pos_right hpi hpos]
    linarith
  exact le_of_mul_le_mul_right hmain hc

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, ⟨hm, _⟩, ⟨hL, _⟩⟩ := h
  refine ⟨coh w hm hL, ?_⟩
  have hv := w.vHalo_pos
  have hvle := speed w hm hL
  rw [div_pow, le_div_iff₀ (by positivity)]
  have hv2 : w.vHalo ^ 2 ≤ (1.21e6 : ℝ) ^ 2 := by nlinarith
  have hc : (6e4 : ℝ) * (1.21e6) ^ 2 ≤ cLight ^ 2 := by norm_num [cLight]
  nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h2 := h.2
  dsimp only at h2
  norm_num [cLight] at h2
