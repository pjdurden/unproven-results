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
/-- Local dark-matter energy density, 0.3 GeV/cm³, expressed in eV per m³. -/
def rhoDM : ℝ := 3e14

/-- Number density of the species (per m³): fraction · ρ / (m c²). -/
def numberDensity (w : World) : ℝ := w.fraction * rhoDM / w.massEV

/-- Mean number of particles in one cube whose side is the de Broglie wavelength. -/
def cellOccupation (w : World) : ℝ := numberDensity w * deBroglie w ^ 3

/-- More than 10^70 dark-matter quanta share each de Broglie cell. -/
def Result (w : World) : Prop := 1e70 ≤ cellOccupation w

-- @@ Proof
lemma eV_pos' : (0:ℝ) < eV := by unfold eV; norm_num

lemma cLight_pos' : (0:ℝ) < cLight := by unfold cLight; norm_num

lemma deBroglie_mul (w : World) :
    deBroglie w * (w.massEV * eV * w.vHalo) = 2 * Real.pi * hbar * cLight ^ 2 := by
  unfold deBroglie
  have hne : w.massEV * eV * w.vHalo ≠ 0 :=
    (mul_pos (mul_pos w.massEV_pos eV_pos') w.vHalo_pos).ne'
  exact div_mul_cancel₀ _ hne

lemma deBroglie_pos (w : World) : 0 < deBroglie w := by
  unfold deBroglie
  apply div_pos
  · have := Real.pi_pos
    unfold hbar cLight
    positivity
  · exact mul_pos (mul_pos w.massEV_pos eV_pos') w.vHalo_pos

lemma lam_mass (w : World) : 1e-6 ≤ deBroglie w * w.massEV := by
  have h := deBroglie_mul w
  have hL := deBroglie_pos w
  have hv := w.vHalo_lt_c
  have hm := w.massEV_pos
  have he := eV_pos'
  have hc := cLight_pos'
  by_contra hcon
  push_neg at hcon
  have hLm : 0 < deBroglie w * w.massEV := mul_pos hL hm
  have h1 : deBroglie w * (w.massEV * eV * w.vHalo) < 1e-6 * eV * cLight := by
    calc deBroglie w * (w.massEV * eV * w.vHalo)
        = (deBroglie w * w.massEV) * eV * w.vHalo := by ring
      _ < (deBroglie w * w.massEV) * eV * cLight :=
          mul_lt_mul_of_pos_left hv (mul_pos hLm he)
      _ < 1e-6 * eV * cLight :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcon he) hc
  rw [h] at h1
  unfold hbar cLight eV at h1
  nlinarith [Real.pi_gt_three]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, hf, ⟨_, hm2⟩, _⟩ := h
  have hm := w.massEV_pos
  have hL := deBroglie_pos w
  have hx := lam_mass w
  have hLm : deBroglie w * w.massEV ≤ deBroglie w * 1e-20 :=
    mul_le_mul_of_nonneg_left hm2 hL.le
  have hL14 : (1e14:ℝ) ≤ deBroglie w := by nlinarith
  have h2 := mul_le_mul hL14 hL14 (by norm_num) hL.le
  have h3 := mul_le_mul h2 hL14 (by norm_num) (mul_self_nonneg (deBroglie w))
  have h3' : (1e42:ℝ) ≤ deBroglie w ^ 3 := by
    have e : deBroglie w ^ 3 = deBroglie w * deBroglie w * deBroglie w := by ring
    rw [e]
    norm_num at h3 ⊢
    linarith
  unfold Result cellOccupation numberDensity rhoDM
  rw [hf, one_mul, div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  unfold Result cellOccupation numberDensity
  norm_num
