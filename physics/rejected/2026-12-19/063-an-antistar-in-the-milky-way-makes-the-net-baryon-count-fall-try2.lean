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
/-- The sources lying inside the Milky Way. -/
def mwSrc (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => w.inMilkyWay s)

/-- The net baryon number of the Milky Way's sources is at least 2 below their total
baryon content, and no universal positive mass per baryon gives every source's mass. -/
def Result (w : World) : Prop :=
  (∑ s ∈ mwSrc w, w.baryonNumber s) + 2 ≤ ∑ s ∈ mwSrc w, |w.baryonNumber s| ∧
  ¬ ∃ m : ℝ, 0 < m ∧ ∀ s, w.inMilkyWay s → w.mass s = m * (w.baryonNumber s : ℝ)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨s, hs, -, hη⟩
  have hB : w.baryonNumber s < 0 := (w.inherit s).2 hη
  have hmem : s ∈ mwSrc w := by simp [mwSrc, hs]
  constructor
  · have h1 : |w.baryonNumber s| - w.baryonNumber s ≤
        ∑ t ∈ mwSrc w, (|w.baryonNumber t| - w.baryonNumber t) :=
      Finset.single_le_sum (f := fun t => |w.baryonNumber t| - w.baryonNumber t)
        (fun t _ => sub_nonneg.mpr (le_abs_self _)) hmem
    have h2 : |w.baryonNumber s| = -w.baryonNumber s := abs_of_neg hB
    rw [h2, Finset.sum_sub_distrib] at h1
    linarith
  · rintro ⟨m, hm, hmass⟩
    have h := hmass s hs
    have hpos := w.mass_pos s
    have hBr : (w.baryonNumber s : ℝ) < 0 := by exact_mod_cast hB
    nlinarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, fun ⟨h, _⟩ => ?_⟩
  have habs : ∀ t, |plainWorld.baryonNumber t| = plainWorld.baryonNumber t := fun t => by
    simp [plainWorld]
  simp only [habs] at h
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨h, -⟩
  by_contra hne
  have hall : ∀ t ∈ mwSrc w, |w.baryonNumber t| = w.baryonNumber t := by
    intro t ht
    have htm : w.inMilkyWay t := by simpa [mwSrc] using ht
    apply abs_of_nonneg
    by_contra hneg
    push_neg at hneg
    exact hne ⟨t, htm, hneg, (w.inherit t).1 hneg⟩
  rw [Finset.sum_congr rfl hall] at h
  linarith
