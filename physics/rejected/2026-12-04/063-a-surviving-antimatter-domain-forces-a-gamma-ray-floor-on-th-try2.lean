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
open Classical in
/-- Total annihilation gamma-ray luminosity (W) of the Milky Way's sources that were born
in a primordial domain with negative baryon asymmetry. -/
def antiDomainGamma (w : World) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.inMilkyWay s ∧ w.eta (w.origin s) < 0), w.gammaLum s

/-- Any galaxy-wide floor `Mdot` on the accretion rate of Milky Way stars forces the gamma-ray
luminosity traced to antimatter birth domains to be at least `2 f Mdot c²`. -/
def Result (w : World) : Prop :=
  ∀ Mdot : ℝ, (∀ s, w.inMilkyWay s → Mdot ≤ w.accretion s) →
    2 * w.gammaFrac * Mdot * lightSpeed ^ 2 ≤ antiDomainGamma w

-- @@ Proof
/-- A galaxy with one ordinary, gas-accreting star born in a matter domain. -/
def gasWorld : World where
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
  intro w h Mdot hM
  obtain ⟨s0, hin, hb, he⟩ := h
  have hf : 0 ≤ 2 * w.gammaFrac := by linarith [w.gammaFrac_mem.1]
  have nonneg : ∀ s, 0 ≤ w.gammaLum s := by
    intro s
    rw [w.annihilation s]
    split_ifs
    · exact mul_nonneg (mul_nonneg hf (w.accretion_nonneg s)) (sq_nonneg _)
    · exact le_refl 0
  have hL : w.gammaLum s0 = 2 * w.gammaFrac * w.accretion s0 * lightSpeed ^ 2 := by
    rw [w.annihilation s0, if_pos hb]
  have hstep : 2 * w.gammaFrac * Mdot * lightSpeed ^ 2 ≤ w.gammaLum s0 := by
    rw [hL]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM s0 hin) hf) (sq_nonneg _)
  unfold antiDomainGamma
  refine hstep.trans (Finset.single_le_sum (f := w.gammaLum) (fun i _ => nonneg i) ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hin, he⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨gasWorld, ?_⟩
  intro h
  have h1 := h 1 (fun _ _ => le_refl _)
  have h0 : antiDomainGamma gasWorld = 0 := by
    unfold antiDomainGamma
    exact Finset.sum_eq_zero (fun _ _ => rfl)
  rw [h0] at h1
  change (2:ℝ) * 1 * 1 * lightSpeed ^ 2 ≤ 0 at h1
  norm_num [lightSpeed] at h1
