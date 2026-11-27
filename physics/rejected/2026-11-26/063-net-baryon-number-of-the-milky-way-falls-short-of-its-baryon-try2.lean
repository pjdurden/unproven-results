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
/-- The sources lying inside the Milky Way. -/
def mwSet (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius)

/-- The Milky Way's net baryon number is strictly less than its total (anti)baryon content,
and if every source in it accretes, its total annihilation gamma-ray luminosity is positive. -/
def Result (w : World) : Prop :=
  ((∑ s ∈ mwSet w, w.baryonNumber s) < (∑ s ∈ mwSet w, |w.baryonNumber s|)) ∧
  ((∀ s ∈ mwSet w, 0 < w.accretion s) → 0 < (∑ s ∈ mwSet w, w.gammaLum s))

-- @@ Proof
lemma mem_mwSet {w : World} {s : Fin w.nSrc} (h : w.inMilkyWay s) : s ∈ mwSet w :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

lemma lightSpeed_pos : (0:ℝ) < lightSpeed := by
  unfold lightSpeed; norm_num

lemma gammaLum_nonneg (w : World) (s : Fin w.nSrc) : 0 ≤ w.gammaLum s := by
  rw [w.annihilation s]
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w.gammaFrac_mem.1.le)
      (w.accretion_nonneg s)) (sq_nonneg _)
  · exact le_refl 0

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨s, hmw, hB, _⟩
  have hs := mem_mwSet hmw
  refine ⟨?_, ?_⟩
  · apply Finset.sum_lt_sum
    · intro i _
      exact le_abs_self _
    · exact ⟨s, hs, lt_of_lt_of_le hB (abs_nonneg _)⟩
  · intro hacc
    apply Finset.sum_pos'
    · intro i _
      exact gammaLum_nonneg w i
    · refine ⟨s, hs, ?_⟩
      rw [w.annihilation s, if_pos hB]
      exact mul_pos (mul_pos (mul_pos two_pos w.gammaFrac_mem.1) (hacc s hs))
        (pow_pos lightSpeed_pos 2)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨plainWorld, ?_⟩
  rintro ⟨h, _⟩
  have hc : (∑ s ∈ mwSet plainWorld, |plainWorld.baryonNumber s|)
      = ∑ s ∈ mwSet plainWorld, plainWorld.baryonNumber s :=
    Finset.sum_congr rfl (fun s _ => abs_of_nonneg (by simp [plainWorld]))
  rw [hc] at h
  exact lt_irrefl _ h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨h, _⟩
  obtain ⟨s, hs, hlt⟩ := Finset.exists_lt_of_sum_lt h
  have hB : w.baryonNumber s < 0 := by
    by_contra hc
    push_neg at hc
    rw [abs_of_nonneg hc] at hlt
    exact lt_irrefl _ hlt
  exact ⟨s, (Finset.mem_filter.mp hs).2, hB, (w.inherit s).mp hB⟩
