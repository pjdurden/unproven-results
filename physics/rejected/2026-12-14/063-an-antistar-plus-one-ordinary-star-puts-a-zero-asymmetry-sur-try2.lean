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
/-- For any continuous asymmetry field matching each star's birth-domain η at its position,
every ordinary-matter star in the Milky Way forces a zero of the field (a baryon-symmetric
surface) somewhere inside the galaxy. -/
def Result (w : World) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous f →
    (∀ t, f (w.pos t) = w.eta (w.origin t)) →
    ∀ s, w.inMilkyWay s → 0 < w.baryonNumber s →
      ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ w.galRadius ∧ f x = 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨a, ha, _, he⟩ f hf hfa s hs hpos
  have hcon : IsPreconnected
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) w.galRadius) :=
    (convex_closedBall _ _).isPreconnected
  have ma : w.pos a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) w.galRadius :=
    mem_closedBall_zero_iff.mpr ha
  have ms : w.pos s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) w.galRadius :=
    mem_closedBall_zero_iff.mpr hs
  have hes : 0 ≤ w.eta (w.origin s) := by
    by_contra h
    have h' : w.eta (w.origin s) < 0 := not_le.mp h
    have := (w.inherit s).mpr h'
    omega
  have h0 : (0 : ℝ) ∈ Set.Icc (f (w.pos a)) (f (w.pos s)) := by
    refine ⟨?_, ?_⟩
    · rw [hfa]; exact he.le
    · rw [hfa]; exact hes
  obtain ⟨x, hx, hx0⟩ := hcon.intermediate_value ma ms hf.continuousOn h0
  exact ⟨x, mem_closedBall_zero_iff.mp hx, hx0⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, fun h => ?_⟩
  obtain ⟨x, -, hx⟩ := h (fun _ => 1) continuous_const
    (fun _ => by simp [plainWorld])
    (⟨0, by simp [plainWorld]⟩ : Fin plainWorld.nSrc)
    (by simp [World.inMilkyWay, plainWorld]) (by simp [plainWorld])
  norm_num at hx
