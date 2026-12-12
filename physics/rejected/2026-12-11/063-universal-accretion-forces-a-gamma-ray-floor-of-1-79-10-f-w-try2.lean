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
/-- The Milky Way sources, as a finite set. -/
def mwSet (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius)

/-- Total annihilation gamma-ray luminosity of all Milky Way sources (W). -/
def totalGamma (w : World) : ℝ := ∑ s ∈ mwSet w, w.gammaLum s

/-- If every Milky Way source accretes at least `m > 0` kg/s, the galaxy's total
annihilation gamma luminosity is at least `1.79e17 · f · m` watts. -/
def Result (w : World) : Prop :=
  ∀ m : ℝ, 0 < m → (∀ s, w.inMilkyWay s → m ≤ w.accretion s) →
    (1.79e17 : ℝ) * w.gammaFrac * m ≤ totalGamma w

-- @@ Proof
lemma gammaLum_nonneg (w : World) (t : Fin w.nSrc) : 0 ≤ w.gammaLum t := by
  rw [w.annihilation t]
  split_ifs
  · have hf := w.gammaFrac_mem.1
    have ha := w.accretion_nonneg t
    positivity
  · exact le_refl 0

lemma two_c_sq : (1.79e17 : ℝ) ≤ 2 * lightSpeed ^ 2 := by
  unfold lightSpeed
  norm_num

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨s, hin, _, heta⟩ m hm hacc
  have hB : w.baryonNumber s < 0 := (w.inherit s).mpr heta
  have hL : w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 := by
    rw [w.annihilation s, if_pos hB]
  have hf : 0 < w.gammaFrac := w.gammaFrac_mem.1
  have hmem : s ∈ mwSet w := by
    simp only [mwSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hin
  have hsingle : w.gammaLum s ≤ totalGamma w :=
    Finset.single_le_sum (fun t _ => gammaLum_nonneg w t) hmem
  have h1 : m ≤ w.accretion s := hacc s hin
  have hstep : 2 * w.gammaFrac * m * lightSpeed ^ 2
      ≤ 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by linarith)) (sq_nonneg _)
  have hc := two_c_sq
  have hfm : 0 < w.gammaFrac * m := mul_pos hf hm
  have h0 : (1.79e17 : ℝ) * w.gammaFrac * m ≤ 2 * w.gammaFrac * m * lightSpeed ^ 2 := by
    nlinarith [hc, hfm]
  linarith [h0, hstep, hL, hsingle]

/-- One ordinary star accreting 1 kg/s: no annihilation at all. -/
def darkWorld : World where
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

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨darkWorld, ?_⟩
  intro h
  have := h 1 one_pos (fun s _ => by simp [darkWorld])
  simp [totalGamma, darkWorld] at this
  norm_num at this
