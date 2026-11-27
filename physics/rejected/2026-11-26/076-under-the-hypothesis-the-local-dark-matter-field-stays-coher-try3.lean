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
/-- Coherence time of the field at a point: time for the de Broglie
    interference pattern to move past it, λ / v (seconds). -/
def coherenceTime (w : World) : ℝ := deBroglie w / w.vHalo

/-- Compton oscillation period of the field, 2πħ / (m c²) (seconds). -/
def oscPeriod (w : World) : ℝ := 2 * Real.pi * hbar / (w.massEV * eV)

/-- Number of field oscillations within one coherence time. -/
def qualityFactor (w : World) : ℝ := coherenceTime w / oscPeriod w

/-- The local dark-matter field is coherent for at least 1e12 s and for at
    least 1e4 oscillation cycles. -/
def Result (w : World) : Prop :=
  1e12 ≤ coherenceTime w ∧ 1e4 ≤ qualityFactor w

-- @@ Proof
lemma core (L m v : ℝ) (hm1 : 1e-22 ≤ m) (hl1 : kpc / 10 ≤ L) (hv : 0 < v)
    (key : L * (m * eV * v) = 2 * Real.pi * hbar * cLight ^ 2) :
    1e12 ≤ L / v ∧ 1e4 ≤ (L / v) / (2 * Real.pi * hbar / (m * eV)) := by
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) hm1
  have heV : (0:ℝ) < eV := by unfold eV; norm_num
  have hkpc : (0:ℝ) < kpc / 10 := by unfold kpc; norm_num
  have hL : 0 < L := lt_of_lt_of_le hkpc hl1
  have hme : 0 < m * eV := mul_pos hm heV
  have hp : 0 < 2 * Real.pi * hbar := by unfold hbar; positivity
  have h2 : kpc / 10 * (kpc / 10) * 1e-22 ≤ L * L * m :=
    mul_le_mul (mul_self_le_mul_self hkpc.le hl1) hm1 (by norm_num) (mul_self_nonneg L)
  have h3 : kpc / 10 * 1e-22 ≤ L * m := mul_le_mul hl1 hm1 (by norm_num) hL.le
  have e2 : L * (m * eV) * v = 2 * Real.pi * hbar * cLight ^ 2 := by
    rw [← key]; ring
  have hvb : v ≤ 2e6 := by
    have h4 : kpc / 10 * 1e-22 * eV * v ≤ L * m * eV * v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 heV.le) hv.le
    have e3 : L * m * eV * v = 2 * Real.pi * hbar * cLight ^ 2 := by
      rw [← e2]; ring
    rw [e3] at h4
    unfold kpc eV hbar cLight at h4
    nlinarith [Real.pi_le_four]
  constructor
  · rw [le_div_iff₀ hv]
    apply le_of_mul_le_mul_right _ (mul_pos hL hme)
    calc 1e12 * v * (L * (m * eV)) = 1e12 * (L * (m * eV) * v) := by ring
      _ = 1e12 * (2 * Real.pi * hbar * cLight ^ 2) := by rw [e2]
      _ ≤ kpc / 10 * (kpc / 10) * 1e-22 * eV := by
          unfold kpc eV hbar cLight
          nlinarith [Real.pi_le_four]
      _ ≤ L * L * m * eV := mul_le_mul_of_nonneg_right h2 heV.le
      _ = L * (L * (m * eV)) := by ring
  · have hT : 0 < 2 * Real.pi * hbar / (m * eV) := div_pos hp hme
    rw [le_div_iff₀ hT, le_div_iff₀ hv]
    have eT : 2 * Real.pi * hbar / (m * eV) * (m * eV) = 2 * Real.pi * hbar :=
      div_mul_cancel₀ _ hme.ne'
    apply le_of_mul_le_mul_right _ hme
    calc 1e4 * (2 * Real.pi * hbar / (m * eV)) * v * (m * eV)
        = 1e4 * v * (2 * Real.pi * hbar / (m * eV) * (m * eV)) := by ring
      _ = 1e4 * v * (2 * Real.pi * hbar) := by rw [eT]
      _ ≤ L * (m * eV) := by
          apply le_of_mul_le_mul_right _ hv
          rw [e2]
          have hv2 : v * v ≤ 2e6 * 2e6 := mul_self_le_mul_self hv.le hvb
          calc 1e4 * v * (2 * Real.pi * hbar) * v
              = (2 * Real.pi * hbar) * (1e4 * (v * v)) := by ring
            _ ≤ (2 * Real.pi * hbar) * (1e4 * (2e6 * 2e6)) :=
                mul_le_mul_of_nonneg_left (by linarith) hp.le
            _ ≤ 2 * Real.pi * hbar * cLight ^ 2 :=
                mul_le_mul_of_nonneg_left (by unfold cLight; norm_num) hp.le

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, _, ⟨hm1, _⟩, ⟨hl1, _⟩⟩ := h
  have hden : 0 < w.massEV * eV * w.vHalo :=
    mul_pos (mul_pos w.massEV_pos (by unfold eV; norm_num)) w.vHalo_pos
  have key : deBroglie w * (w.massEV * eV * w.vHalo)
      = 2 * Real.pi * hbar * cLight ^ 2 := by
    unfold deBroglie
    exact div_mul_cancel₀ _ hden.ne'
  unfold Result qualityFactor coherenceTime oscPeriod
  exact core _ _ _ hm1 hl1 w.vHalo_pos key

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e8, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h.1
  unfold coherenceTime deBroglie at h1
  dsimp only at h1
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by unfold eV; norm_num)] at h1
  unfold hbar cLight eV at h1
  nlinarith [Real.pi_le_four]
