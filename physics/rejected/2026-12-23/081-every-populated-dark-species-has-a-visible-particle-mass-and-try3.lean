-- @@ Hyp
/-- A minimal particle-physics world. Particle species and gauge forces are labelled by
natural numbers. `ordinary` holds the Standard-Model-like (visible) species and
`ordinaryForces` the visible gauge interactions. `charge p f` is the coupling of species
`p` to force `f`. `abundance p` is the cosmological density of species `p`. Dark matter is,
by definition, the total density of all non-ordinary species, and observation says it is
positive. The world does not say whether any mirror sector exists. -/
structure World where
  species : Finset ℕ
  ordinary : Finset ℕ
  ordinary_sub : ordinary ⊆ species
  ordinary_nonempty : ordinary.Nonempty
  forces : Finset ℕ
  ordinaryForces : Finset ℕ
  ordinaryForces_sub : ordinaryForces ⊆ forces
  ordinaryForces_nonempty : ordinaryForces.Nonempty
  mass : ℕ → ℝ
  mass_nonneg : ∀ p, 0 ≤ mass p
  charge : ℕ → ℕ → ℝ
  abundance : ℕ → ℝ
  abundance_nonneg : ∀ p, 0 ≤ abundance p
  dmDensity : ℝ
  dm_def : dmDensity = ∑ p ∈ species \ ordinary, abundance p
  dm_pos : 0 < dmDensity

/-- Mirror-matter hypothesis: every ordinary particle `p` has a distinct, non-ordinary
twin `σ p` of equal mass. Every ordinary force `f` has a distinct, non-ordinary mirror
force `τ f`. Twins carry the same charges under the mirror forces that their partners
carry under the ordinary ones. Twins are blind to ordinary forces, and ordinary particles
are blind to mirror forces. The mirror particles' total abundance is the whole of the dark
matter. -/
def Hypothesis (w : World) : Prop :=
  ∃ (σ τ : ℕ → ℕ),
    Set.InjOn σ (w.ordinary : Set ℕ) ∧
    (∀ p ∈ w.ordinary, σ p ∈ w.species \ w.ordinary) ∧
    Set.InjOn τ (w.ordinaryForces : Set ℕ) ∧
    (∀ f ∈ w.ordinaryForces, τ f ∈ w.forces \ w.ordinaryForces) ∧
    (∀ p ∈ w.ordinary, w.mass (σ p) = w.mass p) ∧
    (∀ p ∈ w.ordinary, ∀ f ∈ w.ordinaryForces,
      w.charge (σ p) (τ f) = w.charge p f ∧ w.charge (σ p) f = 0 ∧ w.charge p (τ f) = 0) ∧
    (∑ p ∈ w.ordinary, w.abundance (σ p) = w.dmDensity)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{
    species := {0, 1}
    ordinary := {0}
    ordinary_sub := by decide
    ordinary_nonempty := ⟨0, by simp⟩
    forces := {0, 1}
    ordinaryForces := {0}
    ordinaryForces_sub := by decide
    ordinaryForces_nonempty := ⟨0, by simp⟩
    mass := fun _ => 1
    mass_nonneg := by intro p; norm_num
    charge := fun p f => if p = f then (1 : ℝ) else 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb _
    simp at ha hb
    rw [ha, hb]
  · intro p _; simp
  · intro a ha b hb _
    simp at ha hb
    rw [ha, hb]
  · intro f _; simp
  · intro p _; rfl
  · intro p hp f hf
    simp at hp hf
    subst hp; subst hf
    simp
  · simp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{
    species := {0, 1}
    ordinary := {0}
    ordinary_sub := by decide
    ordinary_nonempty := ⟨0, by simp⟩
    forces := {0}
    ordinaryForces := {0}
    ordinaryForces_sub := by decide
    ordinaryForces_nonempty := ⟨0, by simp⟩
    mass := fun _ => 1
    mass_nonneg := by intro p; norm_num
    charge := fun _ _ => 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  rintro ⟨σ, τ, -, -, -, hτ, -⟩
  have h := hτ 0 (by simp)
  simp at h

-- @@ Stmt
/-- (1) Every dark species with positive abundance has the mass of some visible species.
(2) Every visible force has a non-visible partner force that no visible species couples to,
under which the dark sector contains at least as many species of each (mass, charge) pair
as the visible sector has under the original force. -/
def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      ∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
  (∀ f ∈ w.ordinaryForces, ∃ g ∈ w.forces \ w.ordinaryForces,
      (∀ p ∈ w.ordinary, w.charge p g = 0) ∧
      ∀ m c : ℝ,
        (w.ordinary.filter (fun p => w.mass p = m ∧ w.charge p f = c)).card ≤
        ((w.species \ w.ordinary).filter (fun q => w.mass q = m ∧ w.charge q g = c)).card)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨σ, τ, hσinj, hσD, hτinj, hτD, hmass, hch, hdm⟩
  refine ⟨?_, ?_⟩
  · intro q hq hpos
    by_contra hne
    push_neg at hne
    have hI : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact hσD p hp
    have himg : ∑ x ∈ w.ordinary.image σ, w.abundance x
        = ∑ p ∈ w.ordinary, w.abundance (σ p) :=
      Finset.sum_image (fun x hx y hy h =>
        hσinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)
    have hsplit := Finset.sum_sdiff hI (f := w.abundance)
    have hzero : ∑ x ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance x = 0 := by
      rw [himg, hdm, w.dm_def] at hsplit
      linarith
    have hq0 : w.abundance q = 0 := by
      have hmem : q ∈ (w.species \ w.ordinary) \ w.ordinary.image σ := by
        refine Finset.mem_sdiff.mpr ⟨hq, ?_⟩
        intro hqI
        obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hqI
        exact hne p hp (by rw [← hpq]; exact hmass p hp)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => w.abundance_nonneg x)).mp hzero q hmem
    linarith
  · intro f hf
    refine ⟨τ f, hτD f hf, fun p hp => (hch p hp f hf).2.2, ?_⟩
    intro m c
    refine Finset.card_le_card_of_injOn σ ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      exact ⟨hσD a ha.1, (hmass a ha.1).trans ha.2.1, (hch a ha.1 f hf).1.trans ha.2.2⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact hσinj (Finset.mem_coe.mpr hx.1) (Finset.mem_coe.mpr hy.1) hxy

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{
    species := {0, 1}
    ordinary := {0}
    ordinary_sub := by decide
    ordinary_nonempty := ⟨0, by simp⟩
    forces := {0}
    ordinaryForces := {0}
    ordinaryForces_sub := by decide
    ordinaryForces_nonempty := ⟨0, by simp⟩
    mass := fun p => if p = 1 then (2 : ℝ) else 1
    mass_nonneg := by intro p; by_cases h : p = 1 <;> norm_num [h]
    charge := fun _ _ => 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  rintro ⟨h, -⟩
  obtain ⟨p, hp, hm⟩ := h 1 (by decide) (by norm_num)
  simp at hp
  subst hp
  norm_num at hm
