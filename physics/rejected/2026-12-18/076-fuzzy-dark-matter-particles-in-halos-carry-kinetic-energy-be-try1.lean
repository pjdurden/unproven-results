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
/-- Non-relativistic kinetic energy per particle, ½ m v², in eV. -/
def kineticEV (w : World) : ℝ :=
  w.massEV * w.vHalo ^ 2 / (2 * cLight ^ 2)

def Result (w : World) : Prop := kineticEV w < 2e-27

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨-, -, ⟨hm1, -⟩, ⟨hd, -⟩⟩ := h
  unfold Result kineticEV
  have hm := w.massEV_pos
  have hv := w.vHalo_pos
  have hX : 0 < w.massEV * w.vHalo := mul_pos hm hv
  have hE : (0:ℝ) < eV := by unfold eV; norm_num
  unfold deBroglie at hd
  rw [le_div_iff₀ (mul_pos (mul_pos hm hE) hv)] at hd
  have hB : w.massEV * w.vHalo ≤ 1.54e-16 := by
    unfold kpc eV hbar cLight at hd
    nlinarith [Real.pi_le_four, Real.pi_gt_three, hX]
  have h2 : (w.massEV * w.vHalo) * (w.massEV * w.vHalo) ≤ 1.54e-16 * 1.54e-16 :=
    mul_le_mul hB hB hX.le (by norm_num)
  have hnn : 0 ≤ w.massEV * w.vHalo ^ 2 := mul_nonneg hm.le (sq_nonneg _)
  have h3 : w.massEV * w.vHalo ^ 2 ≤ 2.3716e-10 := by
    by_contra hc
    push_neg at hc
    have h4 : 1e-22 * (w.massEV * w.vHalo ^ 2) ≤ w.massEV * (w.massEV * w.vHalo ^ 2) :=
      mul_le_mul_of_nonneg_right hm1 hnn
    have h5 : (w.massEV * w.vHalo) * (w.massEV * w.vHalo)
        = w.massEV * (w.massEV * w.vHalo ^ 2) := by ring
    nlinarith
  have hc2 : (0:ℝ) < 2 * cLight ^ 2 := by unfold cLight; norm_num
  rw [div_lt_iff₀ hc2]
  unfold cLight
  nlinarith [h3]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  unfold Result kineticEV
  dsimp only
  unfold cLight
  norm_num
