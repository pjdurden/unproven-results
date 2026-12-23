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
/-- The Milky Way subpopulation of sources. -/
def mwSrc (w : World) : Finset (Fin w.nSrc) := by
  classical
  exact Finset.univ.filter (fun s => w.inMilkyWay s)

/-- (1) Gross minus net baryon number of Milky Way stars is at least 2, and
(2) a uniform accretion floor m > 0 on Milky Way sources forces total galactic
annihilation gamma luminosity of at least 2 f m c². -/
def Result (w : World) : Prop :=
  (2 : ℤ) ≤ ∑ s ∈ mwSrc w, (|w.baryonNumber s| - w.baryonNumber s) ∧
  ∀ m : ℝ, 0 < m → (∀ s, w.inMilkyWay s → m ≤ w.accretion s) →
    2 * w.gammaFrac * m * lightSpeed ^ 2 ≤ ∑ s ∈ mwSrc w, w.gammaLum s

-- @@ Proof
lemma mem_mwSrc (w : World) (s : Fin w.nSrc) (h : w.inMilkyWay s) : s ∈ mwSrc w := by
  classical
  unfold mwSrc
  simp [Finset.mem_filter, h]

lemma gammaLum_nonneg (w : World) (s : Fin w.nSrc) : 0 ≤ w.gammaLum s := by
  rw [w.annihilation s]
  split_ifs
  · have h1 := w.gammaFrac_mem.1
    have h2 := w.accretion_nonneg s
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1.le) h2) (sq_nonneg _)
  · exact le_rfl

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨s, hs, hB, _⟩
  have hmem : s ∈ mwSrc w := mem_mwSrc w s hs
  constructor
  · have hterm : ∀ t ∈ mwSrc w, (0 : ℤ) ≤ |w.baryonNumber t| - w.baryonNumber t :=
      fun t _ => sub_nonneg.mpr (le_abs_self _)
    have hs2 : (2 : ℤ) ≤ |w.baryonNumber s| - w.baryonNumber s := by
      rw [abs_of_neg hB]
      omega
    calc (2 : ℤ) ≤ |w.baryonNumber s| - w.baryonNumber s := hs2
      _ ≤ ∑ t ∈ mwSrc w, (|w.baryonNumber t| - w.baryonNumber t) :=
        Finset.single_le_sum (f := fun t => |w.baryonNumber t| - w.baryonNumber t) hterm hmem
  · intro m _ hacc
    have hL : w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 := by
      rw [w.annihilation s, if_pos hB]
    have hf := w.gammaFrac_mem.1
    calc 2 * w.gammaFrac * m * lightSpeed ^ 2
        ≤ 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (hacc s hs) (by linarith)
      _ = w.gammaLum s := hL.symm
      _ ≤ ∑ t ∈ mwSrc w, w.gammaLum t :=
        Finset.single_le_sum (f := w.gammaLum) (fun t _ => gammaLum_nonneg w t) hmem

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, ?_⟩
  rintro ⟨h1, _⟩
  have hb : ∀ s, plainWorld.baryonNumber s = 1 := fun _ => rfl
  simp only [hb, abs_one, sub_self, Finset.sum_const_zero] at h1
  norm_num at h1
