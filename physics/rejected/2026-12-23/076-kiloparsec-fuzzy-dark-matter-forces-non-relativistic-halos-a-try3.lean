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
/-- Coherence time of the halo wave: one de Broglie wavelength divided by
    the halo speed (seconds). -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Halos are non-relativistic (speed at most 1% of c) and the dark-matter
    field stays coherent for at least 1e12 seconds. -/
def Result (w : World) : Prop :=
  w.vHalo ≤ cLight / 100 ∧ (1e12 : ℝ) ≤ coherenceTime w

-- @@ Proof
lemma eV_pos : (0:ℝ) < eV := by unfold eV; norm_num
lemma kpc_pos : (0:ℝ) < kpc := by unfold kpc; norm_num
lemma hbar_pos : (0:ℝ) < hbar := by unfold hbar; norm_num
lemma cLight_pos : (0:ℝ) < cLight := by unfold cLight; norm_num

lemma deBroglie_pos (w : World) : 0 < deBroglie w := by
  unfold deBroglie
  have := w.massEV_pos
  have := w.vHalo_pos
  have := eV_pos
  have := hbar_pos
  have := cLight_pos
  positivity

lemma deBroglie_mul (w : World) :
    deBroglie w * (w.massEV * eV * w.vHalo) = 2 * Real.pi * hbar * cLight ^ 2 := by
  unfold deBroglie
  have h1 := w.massEV_pos
  have h2 := w.vHalo_pos
  have h3 := eV_pos
  have : w.massEV * eV * w.vHalo ≠ 0 := by positivity
  field_simp

lemma K_le : 2 * Real.pi * hbar * cLight ^ 2 ≤ 8 * hbar * cLight ^ 2 := by
  have h := Real.pi_le_four
  have : 0 < hbar * cLight ^ 2 := by
    have := hbar_pos
    have := cLight_pos
    positivity
  nlinarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨_, _, ⟨hm1, _⟩, ⟨hD1, _⟩⟩ := hw
  have hm := w.massEV_pos
  have hv := w.vHalo_pos
  have he := eV_pos
  have hk := kpc_pos
  have hDp := deBroglie_pos w
  have hK := K_le
  have hmul := deBroglie_mul w
  have hA : (1e-22 : ℝ) * eV * (kpc / 10) ≤ w.massEV * eV * deBroglie w :=
    mul_le_mul (mul_le_mul_of_nonneg_right hm1 he.le) hD1 (by linarith)
      (mul_pos hm he).le
  have hApos : (0:ℝ) < 1e-22 * eV * (kpc / 10) :=
    mul_pos (mul_pos (by norm_num) he) (by linarith)
  have hBpos : 0 < w.massEV * eV * deBroglie w := mul_pos (mul_pos hm he) hDp
  have hvB : w.vHalo * (w.massEV * eV * deBroglie w)
      = 2 * Real.pi * hbar * cLight ^ 2 := by
    rw [← hmul]; ring
  refine ⟨?_, ?_⟩
  · have h1 : w.vHalo * (1e-22 * eV * (kpc / 10)) ≤ 8 * hbar * cLight ^ 2 := by
      calc w.vHalo * (1e-22 * eV * (kpc / 10))
          ≤ w.vHalo * (w.massEV * eV * deBroglie w) :=
            mul_le_mul_of_nonneg_left hA hv.le
        _ = 2 * Real.pi * hbar * cLight ^ 2 := hvB
        _ ≤ 8 * hbar * cLight ^ 2 := hK
    have h2 : w.vHalo ≤ 8 * hbar * cLight ^ 2 / (1e-22 * eV * (kpc / 10)) := by
      rw [le_div_iff₀ hApos]; exact h1
    have h3 : 8 * hbar * cLight ^ 2 / (1e-22 * eV * (kpc / 10)) ≤ cLight / 100 := by
      unfold hbar cLight eV kpc; norm_num
    linarith
  · unfold coherenceTime
    rw [le_div_iff₀ hv]
    have h1 : (1e12 * w.vHalo) * (w.massEV * eV * deBroglie w)
        ≤ 1e12 * (8 * hbar * cLight ^ 2) := by
      calc (1e12 * w.vHalo) * (w.massEV * eV * deBroglie w)
          = 1e12 * (2 * Real.pi * hbar * cLight ^ 2) := by rw [← hvB]; ring
        _ ≤ 1e12 * (8 * hbar * cLight ^ 2) := by linarith
    have h2 : 1e12 * (8 * hbar * cLight ^ 2)
        ≤ (kpc / 10) * (1e-22 * eV * (kpc / 10)) := by
      unfold hbar cLight eV kpc; norm_num
    have h3 : (kpc / 10) * (1e-22 * eV * (kpc / 10))
        ≤ deBroglie w * (w.massEV * eV * deBroglie w) :=
      mul_le_mul hD1 hA hApos.le hDp.le
    exact le_of_mul_le_mul_right (by linarith) hBpos

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    2e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h.1
  dsimp only at h1
  norm_num [cLight] at h1
