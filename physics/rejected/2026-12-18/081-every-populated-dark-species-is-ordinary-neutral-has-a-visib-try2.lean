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
/-- A dark species is populated if it is non-ordinary with positive abundance. In a
mirror-matter world: there are no more populated dark species than visible species, and
each populated dark species has the mass of some visible particle and no ordinary charge. -/
def Result (w : World) : Prop :=
  ((w.species \ w.ordinary).filter (fun q => 0 < w.abundance q)).card ≤ w.ordinary.card ∧
  ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧ ∀ f ∈ w.ordinaryForces, w.charge q f = 0

-- @@ Proof
theorem populated_is_twin (w : World) (σ : ℕ → ℕ)
    (hinj : Set.InjOn σ (w.ordinary : Set ℕ))
    (hmem : ∀ p ∈ w.ordinary, σ p ∈ w.species \ w.ordinary)
    (hsum : ∑ p ∈ w.ordinary, w.abundance (σ p) = w.dmDensity) :
    ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q → q ∈ w.ordinary.image σ := by
  intro q hq hpos
  by_contra hnot
  have hsub : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hmem p hp
  have himg : ∑ x ∈ w.ordinary.image σ, w.abundance x = w.dmDensity := by
    rw [Finset.sum_image (by intro a ha b hb h; exact hinj ha hb h)]
    exact hsum
  have hsd := Finset.sum_sdiff (f := w.abundance) hsub
  have h2 := w.dm_def
  have hzero : ∑ x ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance x = 0 := by
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.abundance_nonneg i)).mp hzero
  have h0 := hall q (Finset.mem_sdiff.mpr ⟨hq, hnot⟩)
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨σ, τ, hinj, hmem, -, -, hmass, hch, hsum⟩
  have key := populated_is_twin w σ hinj hmem hsum
  refine ⟨?_, ?_⟩
  · calc ((w.species \ w.ordinary).filter (fun q => 0 < w.abundance q)).card
        ≤ (w.ordinary.image σ).card := by
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq
          exact key q hq.1 hq.2
      _ ≤ w.ordinary.card := Finset.card_image_le
  · intro q hq hpos
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (key q hq hpos)
    refine ⟨⟨p, hp, hmass p hp⟩, ?_⟩
    intro f hf
    exact (hch p hp f hf).2.1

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
    mass_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    charge := fun _ _ => 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  rintro ⟨-, h⟩
  obtain ⟨⟨p, hp, hm⟩, -⟩ := h 1 (by simp) (by simp)
  simp at hp
  subst hp
  norm_num at hm
