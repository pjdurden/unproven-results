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
/-- If every Milky Way star accretes ordinary matter at a rate of at least `Mdot > 0`, then some
Milky Way star has annihilation gamma luminosity at least `2 f Mdot c²`, and its gamma-ray flux
at every observer inside the Galaxy is at least `f Mdot c² / (8 π R²)` (stated with the
inverse-square denominator `4 π d²` cleared). -/
def Result (w : World) : Prop :=
  ∀ Mdot : ℝ, 0 < Mdot → (∀ s, w.inMilkyWay s → Mdot ≤ w.accretion s) →
    ∃ s, w.inMilkyWay s ∧
      2 * w.gammaFrac * Mdot * lightSpeed ^ 2 ≤ w.gammaLum s ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ w.galRadius →
        4 * Real.pi * ‖x - w.pos s‖ ^ 2 *
            (w.gammaFrac * Mdot * lightSpeed ^ 2 / (8 * Real.pi * w.galRadius ^ 2))
          ≤ w.gammaLum s

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨s, hin, hb, -⟩ Mdot hM hfloor
  have hL : w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 := by
    rw [w.annihilation s]
    exact if_pos hb
  have hf : 0 < w.gammaFrac := w.gammaFrac_mem.1
  have hc : 0 < lightSpeed ^ 2 := by unfold lightSpeed; positivity
  have hacc : Mdot ≤ w.accretion s := hfloor s hin
  have hlum : 2 * w.gammaFrac * Mdot * lightSpeed ^ 2 ≤ w.gammaLum s := by
    rw [hL]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hacc (by linarith)) hc.le
  refine ⟨s, hin, hlum, fun x hx => ?_⟩
  have hR : 0 < w.galRadius := w.galRadius_pos
  have hd : ‖x - w.pos s‖ ≤ 2 * w.galRadius := by
    calc ‖x - w.pos s‖ ≤ ‖x‖ + ‖w.pos s‖ := norm_sub_le _ _
      _ ≤ w.galRadius + w.galRadius := add_le_add hx hin
      _ = 2 * w.galRadius := by ring
  have hd2 : ‖x - w.pos s‖ ^ 2 ≤ (2 * w.galRadius) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hk : 0 ≤ w.gammaFrac * Mdot * lightSpeed ^ 2 / (8 * Real.pi * w.galRadius ^ 2) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg hf.le hM.le) hc.le
    · positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hR0 : w.galRadius ≠ 0 := hR.ne'
  calc 4 * Real.pi * ‖x - w.pos s‖ ^ 2 *
          (w.gammaFrac * Mdot * lightSpeed ^ 2 / (8 * Real.pi * w.galRadius ^ 2))
        ≤ 4 * Real.pi * (2 * w.galRadius) ^ 2 *
          (w.gammaFrac * Mdot * lightSpeed ^ 2 / (8 * Real.pi * w.galRadius ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ hk
          exact mul_le_mul_of_nonneg_left hd2 (by positivity)
    _ = 2 * w.gammaFrac * Mdot * lightSpeed ^ 2 := by
          field_simp
          ring
    _ ≤ w.gammaLum s := hlum

/-- One ordinary star at the galactic centre, accreting 1 kg/s, with no annihilation light. -/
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
  obtain ⟨s, -, hs, -⟩ := h 1 one_pos (fun s _ => by simp [litWorld])
  have h0 : litWorld.gammaLum s = 0 := rfl
  have h1 : litWorld.gammaFrac = 1 := rfl
  rw [h0, h1] at hs
  norm_num [lightSpeed] at hs
