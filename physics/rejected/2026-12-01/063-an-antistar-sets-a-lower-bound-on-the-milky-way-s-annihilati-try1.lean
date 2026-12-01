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
/-- Total annihilation gamma-ray luminosity of sources inside the Milky Way is at least
`2 f ṁ c²` whenever every Milky Way source accretes at least `ṁ`. -/
def Result (w : World) : Prop :=
  ∀ m : ℝ, (∀ s, w.inMilkyWay s → m ≤ w.accretion s) →
    2 * w.gammaFrac * m * lightSpeed ^ 2 ≤
      ∑ s, (if ‖w.pos s‖ ≤ w.galRadius then w.gammaLum s else 0)

-- @@ Proof
/-- A matter-only galaxy: one ordinary star accreting 1 kg/s. -/
def matterWorld : World where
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
  annihilation := fun _ => by norm_num

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨s, hs, hb, _⟩ m hacc
  have hm := hacc s hs
  have hs' : ‖w.pos s‖ ≤ w.galRadius := hs
  have hf := w.gammaFrac_mem.1
  have hc : (0:ℝ) ≤ lightSpeed ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * w.gammaFrac * lightSpeed ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hf.le) hc
  have hnn : ∀ t ∈ (Finset.univ : Finset (Fin w.nSrc)),
      0 ≤ (fun t => if ‖w.pos t‖ ≤ w.galRadius then w.gammaLum t else 0) t := by
    intro t _
    show 0 ≤ (if ‖w.pos t‖ ≤ w.galRadius then w.gammaLum t else 0)
    split_ifs
    · rw [w.annihilation t]
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hf.le)
          (w.accretion_nonneg t)) hc
      · exact le_refl 0
    · exact le_refl 0
  have hsingle := Finset.single_le_sum
    (f := fun t => if ‖w.pos t‖ ≤ w.galRadius then w.gammaLum t else 0)
    hnn (Finset.mem_univ s)
  beta_reduce at hsingle
  rw [if_pos hs', w.annihilation s, if_pos hb] at hsingle
  have hmul := mul_le_mul_of_nonneg_left hm h2
  nlinarith [hsingle, hmul]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨matterWorld, ?_⟩
  intro h
  have hz : (∑ x : Fin matterWorld.nSrc,
      (if ‖matterWorld.pos x‖ ≤ matterWorld.galRadius then matterWorld.gammaLum x else 0))
      = 0 := Finset.sum_eq_zero (fun x _ => by simp [matterWorld])
  have key : (2:ℝ) * matterWorld.gammaFrac * 1 * lightSpeed ^ 2 ≤ 0 :=
    le_trans (h 1 (fun _ _ => by simp [matterWorld])) (le_of_eq hz)
  norm_num [matterWorld, lightSpeed] at key
