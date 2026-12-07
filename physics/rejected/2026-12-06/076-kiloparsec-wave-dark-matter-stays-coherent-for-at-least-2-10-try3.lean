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
/-- Coherence time of the field: time to cross one de Broglie wavelength (s). -/
def cohTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Compton oscillation period of the field, 2πħ / (m c²), in seconds. -/
def oscPeriod (w : World) : ℝ := 2 * Real.pi * hbar / (w.massEV * eV)

/-- The local dark-matter field is a long-lived, nearly monochromatic tone:
    coherent for at least 2×10^12 s, and for at least 3×10^4 oscillations. -/
def Result (w : World) : Prop :=
  (2e12 : ℝ) ≤ cohTime w ∧ (3e4 : ℝ) * oscPeriod w ≤ cohTime w

-- @@ Proof
lemma dmc (a b : ℝ) (hb : b ≠ 0) : a / b * b = a := by
  rw [div_mul_eq_mul_div, mul_div_assoc, div_self hb, mul_one]

lemma Kle : 2 * Real.pi * hbar * cLight ^ 2 ≤ 8 * hbar * cLight ^ 2 := by
  have hhc : (0:ℝ) < hbar * cLight ^ 2 := by unfold hbar cLight; norm_num
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hhc.le, Real.pi_le_four, hhc]

lemma coh_bound (L m v : ℝ) (hm1 : 1e-22 ≤ m) (hv : 0 < v) (hl : kpc / 10 ≤ L)
    (hL : L * (m * eV * v) = 2 * Real.pi * hbar * cLight ^ 2) : (2e12 : ℝ) ≤ L / v := by
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hk : (0:ℝ) < kpc / 10 := by unfold kpc; norm_num
  have hLpos : 0 < L := lt_of_lt_of_le hk hl
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) hm1
  have hsq : kpc / 10 * (kpc / 10) ≤ L * L := mul_self_le_mul_self hk.le hl
  have hme : 1e-22 * eV ≤ m * eV := mul_le_mul_of_nonneg_right hm1 heV.le
  have hprod : kpc / 10 * (kpc / 10) * (1e-22 * eV) ≤ L * L * (m * eV) :=
    mul_le_mul hsq hme (mul_nonneg (by norm_num) heV.le) (mul_self_nonneg L)
  have hnum : (2e12 : ℝ) * (8 * hbar * cLight ^ 2) ≤ kpc / 10 * (kpc / 10) * (1e-22 * eV) := by
    unfold hbar cLight kpc eV; norm_num
  have hc : 0 < L * (m * eV) := mul_pos hLpos (mul_pos hm heV)
  have key : (2e12 : ℝ) * v * (L * (m * eV)) ≤ L * (L * (m * eV)) := by
    calc (2e12 : ℝ) * v * (L * (m * eV)) = 2e12 * (L * (m * eV * v)) := by ring
      _ = 2e12 * (2 * Real.pi * hbar * cLight ^ 2) := by rw [hL]
      _ ≤ 2e12 * (8 * hbar * cLight ^ 2) := mul_le_mul_of_nonneg_left Kle (by norm_num)
      _ ≤ kpc / 10 * (kpc / 10) * (1e-22 * eV) := hnum
      _ ≤ L * L * (m * eV) := hprod
      _ = L * (L * (m * eV)) := by ring
  rw [le_div_iff₀ hv]
  by_contra hcon
  push_neg at hcon
  have := mul_lt_mul_of_pos_right hcon hc
  linarith

lemma q_bound (L m v : ℝ) (hm1 : 1e-22 ≤ m) (hv : 0 < v) (hl : kpc / 10 ≤ L)
    (hL : L * (m * eV * v) = 2 * Real.pi * hbar * cLight ^ 2) :
    (3e4 : ℝ) * (2 * Real.pi * hbar / (m * eV)) ≤ L / v := by
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hk : (0:ℝ) < kpc / 10 := by unfold kpc; norm_num
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) hm1
  have hP : 0 < 2 * Real.pi * hbar := by unfold hbar; positivity
  have hQ0 : 0 < kpc / 10 * (1e-22 * eV) := mul_pos hk (mul_pos (by norm_num) heV)
  have h1 : kpc / 10 * (1e-22 * eV) ≤ L * (m * eV) :=
    mul_le_mul hl (mul_le_mul_of_nonneg_right hm1 heV.le)
      (mul_nonneg (by norm_num) heV.le) (le_trans hk.le hl)
  have hvQ : v * (kpc / 10 * (1e-22 * eV)) ≤ 8 * hbar * cLight ^ 2 := by
    calc v * (kpc / 10 * (1e-22 * eV)) ≤ v * (L * (m * eV)) :=
          mul_le_mul_of_nonneg_left h1 hv.le
      _ = L * (m * eV * v) := by ring
      _ = 2 * Real.pi * hbar * cLight ^ 2 := hL
      _ ≤ 8 * hbar * cLight ^ 2 := Kle
  have hsq := mul_self_le_mul_self (mul_nonneg hv.le hQ0.le) hvQ
  have hnum : (3e4 : ℝ) * ((8 * hbar * cLight ^ 2) * (8 * hbar * cLight ^ 2)) ≤
      cLight ^ 2 * ((kpc / 10 * (1e-22 * eV)) * (kpc / 10 * (1e-22 * eV))) := by
    unfold hbar cLight kpc eV; norm_num
  have hv2 : (3e4 : ℝ) * (v * v) ≤ cLight ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have := mul_lt_mul_of_pos_right hcon (mul_pos hQ0 hQ0)
    nlinarith
  rw [le_div_iff₀ hv]
  have hD : 0 < m * eV := mul_pos hm heV
  have hX : 2 * Real.pi * hbar / (m * eV) * (m * eV) = 2 * Real.pi * hbar := dmc _ _ hD.ne'
  have hc : 0 < m * eV * v := mul_pos hD hv
  by_contra hcon
  push_neg at hcon
  have h2 := mul_lt_mul_of_pos_right hcon hc
  have h3 : (3e4 : ℝ) * (2 * Real.pi * hbar / (m * eV)) * v * (m * eV * v) =
      2 * Real.pi * hbar * (3e4 * (v * v)) := by
    have e1 : (3e4 : ℝ) * (2 * Real.pi * hbar / (m * eV)) * v * (m * eV * v) =
        3e4 * (2 * Real.pi * hbar / (m * eV) * (m * eV)) * (v * v) := by ring
    rw [e1, hX]
    ring
  have h4 := mul_le_mul_of_nonneg_left hv2 hP.le
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨-, -, ⟨hm1, -⟩, hl, -⟩ := h
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hD : 0 < w.massEV * eV := mul_pos w.massEV_pos heV
  have hL : deBroglie w * (w.massEV * eV * w.vHalo) = 2 * Real.pi * hbar * cLight ^ 2 := by
    unfold deBroglie
    exact dmc _ _ (mul_pos hD w.vHalo_pos).ne'
  unfold Result cohTime oscPeriod
  exact ⟨coh_bound _ _ _ hm1 w.vHalo_pos hl hL, q_bound _ _ _ hm1 w.vHalo_pos hl hL⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    1e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  obtain ⟨h1, -⟩ := h
  unfold cohTime deBroglie at h1
  dsimp only at h1
  rw [div_div, le_div_iff₀ (by unfold eV; norm_num)] at h1
  unfold hbar cLight eV at h1
  norm_num at h1
  linarith [Real.pi_le_four]
