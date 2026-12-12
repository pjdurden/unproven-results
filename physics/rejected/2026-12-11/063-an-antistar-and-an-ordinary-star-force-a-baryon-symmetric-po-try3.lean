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
/-- If a continuous asymmetry field matches each star's birth-domain η and the Milky Way
holds an ordinary star, then the field vanishes somewhere inside the galactic radius. -/
def Result (w : World) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous φ →
    (∀ s, φ (w.pos s) = w.eta (w.origin s)) →
    (∃ s, w.inMilkyWay s ∧ 0 < w.baryonNumber s) →
    ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ w.galRadius ∧ φ x = 0

-- @@ Proof
lemma ivt_segment (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφ : Continuous φ)
    (x y : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (h0 : φ x ≤ 0) (h1 : 0 ≤ φ y) :
    ∃ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ≤ R ∧ φ z = 0 := by
  have hc : Continuous (fun t : ℝ => φ (x + t • (y - x))) :=
    hφ.comp (continuous_const.add (continuous_id.smul continuous_const))
  have e0 : (fun t : ℝ => φ (x + t • (y - x))) 0 = φ x := by simp
  have e1 : (fun t : ℝ => φ (x + t • (y - x))) 1 = φ y := by simp
  have hmem : (0:ℝ) ∈ Set.Icc ((fun t : ℝ => φ (x + t • (y - x))) 0)
      ((fun t : ℝ => φ (x + t • (y - x))) 1) := by
    rw [e0, e1]; exact ⟨h0, h1⟩
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hmem
  refine ⟨x + t • (y - x), ?_, ht⟩
  have h1t : 0 ≤ 1 - t := by linarith
  have hxe : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [smul_sub, sub_smul, one_smul]; abel
  calc ‖x + t • (y - x)‖ = ‖(1 - t) • x + t • y‖ := by rw [hxe]
    _ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
    _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * R + t * R :=
        add_le_add (mul_le_mul_of_nonneg_left hx h1t) (mul_le_mul_of_nonneg_left hy ht0)
    _ = R := by ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨a, ha, _, hηa⟩ φ hφ hfit ⟨b, hb, hbpos⟩
  have h1 : ¬ w.baryonNumber b < 0 := by omega
  have h2 : ¬ w.eta (w.origin b) < 0 := fun h => h1 ((w.inherit b).2 h)
  exact ivt_segment φ hφ (w.pos a) (w.pos b) w.galRadius ha hb
    (by rw [hfit]; exact hηa.le) (by rw [hfit]; exact not_lt.mp h2)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, fun h => ?_⟩
  have i0 : (⟨0, by simp [plainWorld]⟩ : Fin plainWorld.nSrc) =
      (⟨0, by simp [plainWorld]⟩ : Fin plainWorld.nSrc) := rfl
  obtain ⟨x, _, hx⟩ := h (fun _ => 1) continuous_const (fun _ => by simp [plainWorld])
    ⟨⟨0, by simp [plainWorld]⟩, by simp [World.inMilkyWay, plainWorld],
      by simp [plainWorld]⟩
  norm_num at hx
