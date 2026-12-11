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
/-- Halo dark-matter speed is at least 100 m/s and at most 1% of the speed of light. -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ 100 * w.vHalo ≤ cLight

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, ⟨hm1, hm2⟩, hlo, hhi⟩ := h
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hD : 0 < w.massEV * eV * w.vHalo :=
    mul_pos (mul_pos w.massEV_pos heV) w.vHalo_pos
  have hv := w.vHalo_pos
  unfold deBroglie at hlo hhi
  rw [le_div_iff₀ hD] at hlo
  rw [div_le_iff₀ hD] at hhi
  have hP : 0 < hbar * cLight ^ 2 := by unfold hbar cLight; norm_num
  have hpi4 := Real.pi_le_four
  have hpi3 := Real.pi_gt_three
  constructor
  · by_contra hc
    push_neg at hc
    have h2 : w.massEV * w.vHalo ≤ 1e-20 * w.vHalo :=
      mul_le_mul_of_nonneg_right hm2 hv.le
    have hX : w.massEV * w.vHalo < 1e-18 := by linarith
    have hK : 0 < 10 * kpc * eV := by unfold kpc eV; norm_num
    have hY : (10 * kpc * eV) * (w.massEV * w.vHalo) < (10 * kpc * eV) * 1e-18 :=
      mul_lt_mul_of_pos_left hX hK
    have e : 10 * kpc * (w.massEV * eV * w.vHalo)
        = (10 * kpc * eV) * (w.massEV * w.vHalo) := by ring
    have hπ : 6 * (hbar * cLight ^ 2) ≤ 2 * Real.pi * hbar * cLight ^ 2 := by
      nlinarith
    have hnum : (10 * kpc * eV) * 1e-18 < 6 * (hbar * cLight ^ 2) := by
      unfold kpc eV hbar cLight; norm_num
    linarith
  · by_contra hc
    push_neg at hc
    have h2 : 1e-22 * w.vHalo ≤ w.massEV * w.vHalo :=
      mul_le_mul_of_nonneg_right hm1 hv.le
    have hX : 1e-22 * (cLight / 100) < w.massEV * w.vHalo := by linarith
    have hK : 0 < kpc / 10 * eV := by unfold kpc eV; norm_num
    have hY : (kpc / 10 * eV) * (1e-22 * (cLight / 100))
        < (kpc / 10 * eV) * (w.massEV * w.vHalo) :=
      mul_lt_mul_of_pos_left hX hK
    have e : kpc / 10 * (w.massEV * eV * w.vHalo)
        = (kpc / 10 * eV) * (w.massEV * w.vHalo) := by ring
    have hπ : 2 * Real.pi * hbar * cLight ^ 2 ≤ 8 * (hbar * cLight ^ 2) := by
      nlinarith
    have hnum : 8 * (hbar * cLight ^ 2) < (kpc / 10 * eV) * (1e-22 * (cLight / 100)) := by
      unfold kpc eV hbar cLight; norm_num
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h.1
  dsimp only at h1
  norm_num at h1
