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
/-- Gross minus net baryon number of the Milky Way's stellar sources:
`∑_{s in MW} (|B_s| - B_s)`. -/
def gapB (w : World) : ℤ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.inMilkyWay s),
    (|w.baryonNumber s| - w.baryonNumber s)

/-- The gross baryon count of Milky Way stars exceeds its net baryon number by at least 2. -/
def Result (w : World) : Prop := 2 ≤ gapB w

-- @@ Proof
open Classical

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨s, hs, hB, -⟩
  unfold Result gapB
  have hterm : 2 ≤ |w.baryonNumber s| - w.baryonNumber s := by
    rw [abs_of_neg hB]
    omega
  refine le_trans hterm ?_
  exact Finset.single_le_sum
    (f := fun t => |w.baryonNumber t| - w.baryonNumber t)
    (fun t _ => sub_nonneg.mpr (le_abs_self _))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, ?_⟩
  intro h
  unfold Result gapB at h
  have hf : (fun t => |plainWorld.baryonNumber t| - plainWorld.baryonNumber t)
      = fun _ => (0 : ℤ) := by
    funext t
    show |(1 : ℤ)| - 1 = 0
    simp
  rw [hf] at h
  simp at h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w h
  unfold Result gapB at h
  by_contra hne
  have hz : ∀ t, w.inMilkyWay t →
      |w.baryonNumber t| - w.baryonNumber t = 0 := by
    intro t hmw
    have hnn : 0 ≤ w.baryonNumber t := by
      by_contra hneg
      have hlt : w.baryonNumber t < 0 := not_le.mp hneg
      exact hne ⟨t, hmw, hlt, (w.inherit t).mp hlt⟩
    rw [abs_of_nonneg hnn]
    ring
  rw [Finset.sum_eq_zero (fun t ht => hz t (Finset.mem_filter.mp ht).2)] at h
  omega
