-- @@ Hyp
/-- Speed of light in m/s. -/
def lightSpeed : ℝ := 299792458

/-- A toy model of the Milky Way's stellar sources and the primordial (post-Big-Bang)
baryon-asymmetry domains they formed from. It holds only modelling assumptions.
Nothing in it says whether any antimatter domain or antistar exists. -/
structure World : Type where
  /-- number of point sources (stars) considered -/
  nSrc : ℕ
  /-- number of primordial domains left after baryogenesis -/
  nReg : ℕ
  /-- galactocentric position of each source (kpc) -/
  pos : Fin nSrc → EuclideanSpace ℝ (Fin 3)
  /-- stellar mass (solar masses) -/
  mass : Fin nSrc → ℝ
  /-- net baryon number of each source (negative = made of antibaryons) -/
  baryonNumber : Fin nSrc → ℤ
  /-- primordial baryon-to-photon asymmetry η of each domain (sign = matter/antimatter) -/
  eta : Fin nReg → ℝ
  /-- the primordial domain whose material formed each source -/
  origin : Fin nSrc → Fin nReg
  /-- radius of the Milky Way (kpc) -/
  galRadius : ℝ
  /-- rate at which ordinary interstellar matter is accreted onto the source (kg/s) -/
  accretion : Fin nSrc → ℝ
  /-- fraction of annihilation energy released as gamma rays -/
  gammaFrac : ℝ
  /-- gamma-ray luminosity from annihilation at the stellar surface (W) -/
  gammaLum : Fin nSrc → ℝ
  mass_pos : ∀ s, 0 < mass s
  /-- every star is a lump of baryonic (or antibaryonic) matter -/
  baryon_ne : ∀ s, baryonNumber s ≠ 0
  galRadius_pos : 0 < galRadius
  accretion_nonneg : ∀ s, 0 ≤ accretion s
  gammaFrac_mem : 0 < gammaFrac ∧ gammaFrac ≤ 1
  /-- baryon number is conserved, so a star has the matter/antimatter sign of its birth domain -/
  inherit : ∀ s, (baryonNumber s < 0 ↔ eta (origin s) < 0)
  /-- ordinary matter falling onto an antistar annihilates with an equal mass of antimatter:
  L_γ = f · 2 · Ṁ · c²; there is no annihilation on an ordinary star -/
  annihilation : ∀ s, gammaLum s =
    if baryonNumber s < 0 then 2 * gammaFrac * accretion s * lightSpeed ^ 2 else 0

/-- A source lies inside the Milky Way. -/
def World.inMilkyWay (w : World) (s : Fin w.nSrc) : Prop := ‖w.pos s‖ ≤ w.galRadius

/-- The claim: an antimatter domain survived from the Big Bang, and some source in the
Milky Way is a star made of antimatter that formed from such a domain. -/
def Hypothesis (w : World) : Prop :=
  ∃ s : Fin w.nSrc, w.inMilkyWay s ∧ w.baryonNumber s < 0 ∧ w.eta (w.origin s) < 0

/-- Example world: one antistar at the galactic centre, born in an antimatter domain. -/
def antiWorld : World where
  nSrc := 1
  nReg := 1
  pos := fun _ => 0
  mass := fun _ => 1
  baryonNumber := fun _ => -1
  eta := fun _ => -1
  origin := fun _ => 0
  galRadius := 1
  accretion := fun _ => 0
  gammaFrac := 1
  gammaLum := fun _ => 0
  mass_pos := fun _ => one_pos
  baryon_ne := fun _ => by norm_num
  galRadius_pos := one_pos
  accretion_nonneg := fun _ => le_refl 0
  gammaFrac_mem := ⟨one_pos, le_refl 1⟩
  inherit := fun _ => by norm_num
  annihilation := fun _ => by simp

/-- Example world: one ordinary star born in a matter domain. -/
def plainWorld : World where
  nSrc := 1
  nReg := 1
  pos := fun _ => 0
  mass := fun _ => 1
  baryonNumber := fun _ => 1
  eta := fun _ => 1
  origin := fun _ => 0
  galRadius := 1
  accretion := fun _ => 0
  gammaFrac := 1
  gammaLum := fun _ => 0
  mass_pos := fun _ => one_pos
  baryon_ne := fun _ => by norm_num
  galRadius_pos := one_pos
  accretion_nonneg := fun _ => le_refl 0
  gammaFrac_mem := ⟨one_pos, le_refl 1⟩
  inherit := fun _ => by norm_num
  annihilation := fun _ => by simp

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨antiWorld, ⟨0, by simp [antiWorld]⟩, ?_, ?_, ?_⟩
  · simp [World.inMilkyWay, antiWorld]
  · simp [antiWorld]
  · simp [antiWorld]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨plainWorld, ?_⟩
  rintro ⟨s, _, h, _⟩
  simp [plainWorld] at h

-- @@ Stmt
/-- Annihilation gamma-ray flux received at position `o` from source `s` (W per kpc²). -/
def World.gammaFlux (w : World) (o : EuclideanSpace ℝ (Fin 3)) (s : Fin w.nSrc) : ℝ :=
  w.gammaLum s / (4 * Real.pi * dist o (w.pos s) ^ 2)

/-- If every Milky Way source accretes at least `Mmin`, then any observer not located on a
source receives, from some Milky Way source, gamma flux at least
`f · Mmin · c² / (2π (‖o‖ + R_gal)²)`. -/
def Result (w : World) : Prop :=
  ∀ (Mmin : ℝ) (o : EuclideanSpace ℝ (Fin 3)),
    (∀ s, w.inMilkyWay s → Mmin ≤ w.accretion s) →
    (∀ s, o ≠ w.pos s) →
    ∃ s, w.inMilkyWay s ∧
      w.gammaFlux o s ≥
        w.gammaFrac * Mmin * lightSpeed ^ 2 / (2 * Real.pi * (‖o‖ + w.galRadius) ^ 2)

-- @@ Proof
lemma flux_floor (f M A c2 d D : ℝ) (hf : 0 < f) (hMA : M ≤ A) (hA : 0 ≤ A)
    (hc : 0 < c2) (hd : 0 < d) (hdD : d ≤ D) :
    f * M * c2 / (2 * Real.pi * D ^ 2) ≤ 2 * f * A * c2 / (4 * Real.pi * d ^ 2) := by
  have hD : 0 < D := lt_of_lt_of_le hd hdD
  have hsq : d ^ 2 ≤ D ^ 2 := by nlinarith
  have hkey : M * d ^ 2 ≤ A * D ^ 2 := by
    nlinarith [mul_nonneg hA (sub_nonneg.2 hsq), mul_nonneg (sub_nonneg.2 hMA) (sq_nonneg d)]
  have hk : 0 < 4 * Real.pi * f * c2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hf) hc
  rw [div_le_div_iff₀ (mul_pos (mul_pos two_pos Real.pi_pos) (pow_pos hD 2))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hd 2))]
  calc f * M * c2 * (4 * Real.pi * d ^ 2) = (4 * Real.pi * f * c2) * (M * d ^ 2) := by ring
    _ ≤ (4 * Real.pi * f * c2) * (A * D ^ 2) := mul_le_mul_of_nonneg_left hkey hk.le
    _ = 2 * f * A * c2 * (2 * Real.pi * D ^ 2) := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨s, hs, hb, -⟩ Mmin o hacc hsep
  refine ⟨s, hs, ?_⟩
  have hL : w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 := by
    rw [w.annihilation s]
    simp [hb]
  have hs' : ‖w.pos s‖ ≤ w.galRadius := hs
  have hd : 0 < dist o (w.pos s) := dist_pos.mpr (hsep s)
  have hdD : dist o (w.pos s) ≤ ‖o‖ + w.galRadius := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hc : (0 : ℝ) < lightSpeed ^ 2 := by unfold lightSpeed; norm_num
  show w.gammaFrac * Mmin * lightSpeed ^ 2 / (2 * Real.pi * (‖o‖ + w.galRadius) ^ 2)
      ≤ w.gammaLum s / (4 * Real.pi * dist o (w.pos s) ^ 2)
  rw [hL]
  exact flux_floor _ _ _ _ _ _ w.gammaFrac_mem.1 (hacc s hs) (w.accretion_nonneg s) hc hd hdD

/-- One ordinary, accreting star at the galactic centre. -/
def litWorld : World where
  nSrc := 1
  nReg := 1
  pos := fun _ => 0
  mass := fun _ => 1
  baryonNumber := fun _ => 1
  eta := fun _ => 1
  origin := fun _ => 0
  galRadius := 1
  accretion := fun _ => 1
  gammaFrac := 1
  gammaLum := fun _ => 0
  mass_pos := fun _ => one_pos
  baryon_ne := fun _ => by norm_num
  galRadius_pos := one_pos
  accretion_nonneg := fun _ => zero_le_one
  gammaFrac_mem := ⟨one_pos, le_refl 1⟩
  inherit := fun _ => by norm_num
  annihilation := fun _ => by simp

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨litWorld, fun h => ?_⟩
  have hex : ∃ o : EuclideanSpace ℝ (Fin 3), o ≠ 0 := by
    first
      | exact ⟨_, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 0⟩
      | exact exists_ne 0
      | exact ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨o, ho⟩ := hex
  have hsep : ∀ s : Fin litWorld.nSrc, o ≠ litWorld.pos s := by
    intro s hs
    exact ho hs
  have hacc : ∀ s, litWorld.inMilkyWay s → (1 : ℝ) ≤ litWorld.accretion s := by
    intro s _
    simp [litWorld]
  obtain ⟨s, -, hs⟩ := h 1 o hacc hsep
  have hflux : litWorld.gammaFlux o s = 0 := by
    simp [World.gammaFlux, litWorld]
  rw [hflux] at hs
  have hpos : 0 < litWorld.gammaFrac * 1 * lightSpeed ^ 2 /
      (2 * Real.pi * (‖o‖ + litWorld.galRadius) ^ 2) := by
    show (0 : ℝ) < 1 * 1 * lightSpeed ^ 2 / (2 * Real.pi * (‖o‖ + 1) ^ 2)
    unfold lightSpeed
    positivity
  linarith
