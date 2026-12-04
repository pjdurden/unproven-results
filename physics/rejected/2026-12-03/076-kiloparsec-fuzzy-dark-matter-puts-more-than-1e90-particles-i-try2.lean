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
/-- Reference halo dark-matter density, 0.4 GeV/cm³, in eV per m³. -/
def rhoRef : ℝ := 4e14

/-- Mean number of particles of this species in one de Broglie volume λ³
    at the reference halo density. -/
def occupation (w : World) : ℝ :=
  w.fraction * rhoRef / w.massEV * (deBroglie w) ^ 3

/-- Consistency with quantum statistics: either bosons, or at most
    2s+1 particles per de Broglie cell (Pauli exclusion for spin s). -/
def PauliAllowed (w : World) : Prop :=
  Even w.twiceSpin ∨ occupation w ≤ (w.twiceSpin : ℝ) + 1

def Result (w : World) : Prop :=
  1e90 ≤ occupation w ∧ PauliAllowed w

-- @@ Proof
lemma occ_big (w : World) (hf : w.fraction = 1) (hm2 : w.massEV ≤ 1e-20)
    (hl : kpc / 10 ≤ deBroglie w) : 1e90 ≤ occupation w := by
  unfold occupation
  rw [hf]
  have hm := w.massEV_pos
  have hlam : (3e18:ℝ) ≤ deBroglie w := by
    have : (3e18:ℝ) ≤ kpc / 10 := by unfold kpc; norm_num
    linarith
  have hn : (4e34:ℝ) ≤ 1 * rhoRef / w.massEV := by
    unfold rhoRef
    rw [le_div_iff₀ hm]
    nlinarith
  have hc : (2.7e55:ℝ) ≤ (deBroglie w) ^ 3 := by
    have h3 : (3e18:ℝ) ^ 3 ≤ (deBroglie w) ^ 3 := by gcongr
    have he : (2.7e55:ℝ) = (3e18:ℝ) ^ 3 := by norm_num
    linarith
  calc (1e90:ℝ) ≤ 4e34 * 2.7e55 := by norm_num
    _ ≤ 1 * rhoRef / w.massEV * deBroglie w ^ 3 :=
        mul_le_mul hn hc (by norm_num) (by linarith)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨hs, hf, ⟨_, hm2⟩, ⟨hl1, _⟩⟩ := h
  exact ⟨occ_big w hf hm2 hl1, Or.inl hs⟩

/-- A species making up none of the dark matter. -/
def nullW : World :=
  ⟨0, 1e-22, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨nullW, ?_⟩
  intro h
  have h1 := h.1
  unfold occupation at h1
  norm_num [nullW] at h1

/-- A spin-1/2 fermion with the hypothesised mass and full abundance. -/
def fermW : World :=
  ⟨1, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩

lemma fermW_lam : kpc / 10 ≤ deBroglie fermW := by
  show kpc / 10 ≤ 2 * Real.pi * hbar * cLight ^ 2 / (1e-22 * eV * 1e5)
  unfold kpc hbar cLight eV
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [Real.pi_gt_three, Real.pi_le_four]

/-- A fermion with the hypothesised mass, kiloparsec wavelength and full
    abundance would violate Pauli exclusion. -/
theorem fermion_fails : ∃ w : World, Odd w.twiceSpin ∧ w.fraction = 1 ∧
    1e-22 ≤ w.massEV ∧ w.massEV ≤ 1e-20 ∧ kpc / 10 ≤ deBroglie w ∧
    ¬ Result w := by
  have hbig : 1e90 ≤ occupation fermW :=
    occ_big fermW rfl (by norm_num [fermW]) fermW_lam
  refine ⟨fermW, ⟨0, rfl⟩, rfl, by norm_num [fermW], by norm_num [fermW],
    fermW_lam, ?_⟩
  intro h
  rcases h.2 with he | hle
  · exact Nat.not_even_one he
  · have hs : ((fermW.twiceSpin : ℕ) : ℝ) = 1 := by
      show ((1 : ℕ) : ℝ) = 1
      exact Nat.cast_one
    rw [hs] at hle
    linarith
