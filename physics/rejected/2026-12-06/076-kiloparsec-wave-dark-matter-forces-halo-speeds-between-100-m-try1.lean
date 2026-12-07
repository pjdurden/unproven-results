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
/-- Halo particles move non-relativistically (at most 1% of light speed)
    but are not arbitrarily cold (at least 100 m/s). -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ cLight / 100

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨_, _, ⟨hm1, hm2⟩, hl1, hl2⟩ := h
  have hm := w.massEV_pos
  have hv := w.vHalo_pos
  have heV : (0 : ℝ) < eV := by unfold eV; norm_num
  have hD : 0 < w.massEV * eV * w.vHalo := mul_pos (mul_pos hm heV) hv
  unfold deBroglie at hl1 hl2
  rw [le_div_iff₀ hD] at hl1
  rw [div_le_iff₀ hD] at hl2
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_le_four
  have a1 : 0 ≤ (w.massEV - 1e-22) * w.vHalo := mul_nonneg (by linarith) hv.le
  have a2 : 0 ≤ (1e-20 - w.massEV) * w.vHalo := mul_nonneg (by linarith) hv.le
  have hk : kpc = 3.0856775814913673e19 := rfl
  have hh : hbar = 1.054571817e-34 := rfl
  have hc : cLight = 299792458 := rfl
  have he : eV = 1.602176634e-19 := rfl
  rw [hk, hh, hc, he] at hl1 hl2
  unfold Result
  rw [hc]
  refine ⟨?_, ?_⟩
  · nlinarith [a1, a2, p1, p2, hv]
  · nlinarith [a1, a2, p1, p2, hv]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h2 := h.2
  dsimp only at h2
  unfold cLight at h2
  norm_num at h2
