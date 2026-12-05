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
/-- If every Milky Way source sits below a gamma-ray flux cap `F` as seen by an observer
at `x`, then some Milky Way star accretes at most `2πF(R+‖x‖)²/(f c²)`. -/
def Result (w : World) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 3)) (F : ℝ), 0 ≤ F →
    (∀ s, w.inMilkyWay s → w.gammaLum s ≤ 4 * Real.pi * F * ‖w.pos s - x‖ ^ 2) →
    ∃ s, w.inMilkyWay s ∧
      w.accretion s ≤
        2 * Real.pi * F * (w.galRadius + ‖x‖) ^ 2 / (w.gammaFrac * lightSpeed ^ 2)

-- @@ Proof
/-- One ordinary star, accreting 1 kg/s, gamma-silent. -/
def starvedWorld : World where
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

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨s, hmw, hb, -⟩ x F hF hflux
  refine ⟨s, hmw, ?_⟩
  have hL := hflux s hmw
  rw [w.annihilation s, if_pos hb] at hL
  have hf := w.gammaFrac_mem.1
  have hc : (0:ℝ) < lightSpeed ^ 2 := by unfold lightSpeed; positivity
  have hmw' : ‖w.pos s‖ ≤ w.galRadius := hmw
  have hd : ‖w.pos s - x‖ ≤ w.galRadius + ‖x‖ :=
    (norm_sub_le _ _).trans (by linarith)
  have hd2 : ‖w.pos s - x‖ ^ 2 ≤ (w.galRadius + ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hpi := Real.pi_pos
  have hmono : 4 * Real.pi * F * ‖w.pos s - x‖ ^ 2
      ≤ 4 * Real.pi * F * (w.galRadius + ‖x‖) ^ 2 := by
    apply mul_le_mul_of_nonneg_left hd2
    positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨starvedWorld, fun h => ?_⟩
  obtain ⟨s, -, hs⟩ := h 0 0 le_rfl (fun s _ => by simp [starvedWorld])
  have h1 : starvedWorld.accretion s = 1 := rfl
  have h2 : starvedWorld.accretion s ≤ 0 := by
    simpa using hs
  linarith
