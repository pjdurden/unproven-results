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
def Result (w : World) : Prop :=
  w.ordinary.card ≤ (w.species \ w.ordinary).card ∧
  (∑ p ∈ w.ordinary, w.mass p) ≤ (∑ q ∈ w.species \ w.ordinary, w.mass q) ∧
  ((∃ p ∈ w.ordinary, ∃ f ∈ w.ordinaryForces, w.charge p f ≠ 0) →
    ∃ g ∈ w.forces \ w.ordinaryForces, ∃ q ∈ w.species \ w.ordinary,
      w.charge q g ≠ 0 ∧ ∀ p ∈ w.ordinary, w.charge p g = 0)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨σ, τ, hσ, hσmem, _hτ, hτmem, hmass, hcharge, _hab⟩ := hw
  have himg : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hσmem p hp
  refine ⟨?_, ?_, ?_⟩
  · have h := Finset.card_le_card himg
    rwa [Finset.card_image_of_injOn hσ] at h
  · calc (∑ p ∈ w.ordinary, w.mass p)
        = ∑ p ∈ w.ordinary, w.mass (σ p) :=
          Finset.sum_congr rfl (fun p hp => (hmass p hp).symm)
      _ = ∑ q ∈ w.ordinary.image σ, w.mass q := by
          rw [Finset.sum_image]
          intro x hx y hy h
          exact hσ hx hy h
      _ ≤ ∑ q ∈ w.species \ w.ordinary, w.mass q :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun q _ _ => w.mass_nonneg q)
  · rintro ⟨p, hp, f, hf, hne⟩
    obtain ⟨hc, _, _⟩ := hcharge p hp f hf
    refine ⟨τ f, hτmem f hf, σ p, hσmem p hp, ?_, ?_⟩
    · rw [hc]; exact hne
    · intro p' hp'
      exact (hcharge p' hp' f hf).2.2

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{
    species := {0, 1, 2}
    ordinary := {0, 1}
    ordinary_sub := by decide
    ordinary_nonempty := ⟨0, by simp⟩
    forces := {0}
    ordinaryForces := {0}
    ordinaryForces_sub := by decide
    ordinaryForces_nonempty := ⟨0, by simp⟩
    mass := fun _ => 1
    mass_nonneg := by intro p; norm_num
    charge := fun _ _ => 0
    abundance := fun p => if p = 2 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 2 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1, 2} : Finset ℕ) \ {0, 1} = {2} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  intro h
  unfold Result at h
  exact absurd h.1 (by decide)
