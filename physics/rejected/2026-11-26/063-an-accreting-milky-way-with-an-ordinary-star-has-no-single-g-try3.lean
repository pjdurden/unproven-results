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
/-- If every Milky Way source accretes and at least one is an ordinary star, then two Milky Way
sources differ in gamma-ray yield per accreted mass by exactly 2 f c², and no single
efficiency ε gives L_γ = ε Ṁ for all Milky Way sources. -/
def Result (w : World) : Prop :=
  (∀ s, w.inMilkyWay s → 0 < w.accretion s) →
  (∃ t, w.inMilkyWay t ∧ 0 < w.baryonNumber t) →
  ∃ s, w.inMilkyWay s ∧ ∃ t, w.inMilkyWay t ∧
    w.gammaLum s / w.accretion s - w.gammaLum t / w.accretion t
      = 2 * w.gammaFrac * lightSpeed ^ 2 ∧
    ¬ ∃ ε : ℝ, ∀ u, w.inMilkyWay u → w.gammaLum u = ε * w.accretion u

-- @@ Proof
/-- One ordinary star at the galactic centre, accreting at unit rate. -/
def accretingWorld : World where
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
  intro w hH
  obtain ⟨s, hs, hB, -⟩ := hH
  unfold Result
  rintro hacc ⟨t, ht, hBt⟩
  have hLs := w.annihilation s
  rw [if_pos hB] at hLs
  have hLt := w.annihilation t
  rw [if_neg (not_lt.mpr hBt.le)] at hLt
  have hMs : 0 < w.accretion s := hacc s hs
  have hMt : 0 < w.accretion t := hacc t ht
  have hf : 0 < w.gammaFrac := w.gammaFrac_mem.1
  have hc : (0 : ℝ) < lightSpeed := by norm_num [lightSpeed]
  refine ⟨s, hs, t, ht, ?_, ?_⟩
  · rw [hLs, hLt, zero_div, sub_zero, div_eq_iff hMs.ne']
    ring
  · rintro ⟨ε, hε⟩
    have e1 := hε t ht
    rw [hLt] at e1
    have hε0 : ε = 0 := by
      rcases mul_eq_zero.mp e1.symm with h | h
      · exact h
      · exact absurd h hMt.ne'
    have e2 := hε s hs
    rw [hLs, hε0, zero_mul] at e2
    have hpos : 0 < 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 :=
      mul_pos (mul_pos (mul_pos two_pos hf) hMs) (pow_pos hc 2)
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨accretingWorld, fun h => ?_⟩
  unfold Result at h
  let s0 : Fin accretingWorld.nSrc := ⟨0, by simp [accretingWorld]⟩
  have hm : accretingWorld.inMilkyWay s0 := by
    simp [World.inMilkyWay, accretingWorld, s0]
  obtain ⟨_, _, _, _, _, hne⟩ :=
    h (fun _ _ => by simp [accretingWorld]) ⟨s0, hm, by simp [accretingWorld, s0]⟩
  exact hne ⟨0, fun _ _ => by simp [accretingWorld]⟩
