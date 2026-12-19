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
/-- Squared gauge-charge content of the visible sector: ordinary species, ordinary forces. -/
def visibleChargeSq (w : World) : ℝ :=
  ∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2

/-- Squared gauge-charge content of the whole world: all species, all forces. -/
def totalChargeSq (w : World) : ℝ :=
  ∑ q ∈ w.species, ∑ g ∈ w.forces, w.charge q g ^ 2

/-- The world's total squared gauge charge is at least twice the visible sector's. -/
def Result (w : World) : Prop := 2 * visibleChargeSq w ≤ totalChargeSq w

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨σ, τ, hσi, hσm, hτi, hτm, -, hch, -⟩
  unfold Result visibleChargeSq totalChargeSq
  -- step 1: split rows into dark and visible
  have hsplit : ∑ q ∈ w.species, ∑ g ∈ w.forces, w.charge q g ^ 2
      = ∑ q ∈ w.species \ w.ordinary, ∑ g ∈ w.forces, w.charge q g ^ 2
        + ∑ q ∈ w.ordinary, ∑ g ∈ w.forces, w.charge q g ^ 2 :=
    (Finset.sum_sdiff w.ordinary_sub).symm
  -- step 2: visible rows dominate the visible block
  have hvis : ∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2
      ≤ ∑ q ∈ w.ordinary, ∑ g ∈ w.forces, w.charge q g ^ 2 := by
    apply Finset.sum_le_sum
    intro p _
    exact Finset.sum_le_sum_of_subset_of_nonneg w.ordinaryForces_sub
      (fun _ _ _ => sq_nonneg _)
  -- step 3: dark rows dominate the twin rows
  have himg : ∑ q ∈ w.ordinary.image σ, ∑ g ∈ w.forces, w.charge q g ^ 2
      ≤ ∑ q ∈ w.species \ w.ordinary, ∑ g ∈ w.forces, w.charge q g ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hσm p hp
    · intro q _ _
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum : ∑ q ∈ w.ordinary.image σ, ∑ g ∈ w.forces, w.charge q g ^ 2
      = ∑ p ∈ w.ordinary, ∑ g ∈ w.forces, w.charge (σ p) g ^ 2 :=
    Finset.sum_image (by intro a ha b hb h; exact hσi ha hb h)
  rw [hsum] at himg
  -- step 4: each twin row contains a copy of its partner's visible row
  have htw : ∀ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2
      ≤ ∑ g ∈ w.forces, w.charge (σ p) g ^ 2 := by
    intro p hp
    have h1 : ∑ g ∈ w.ordinaryForces.image τ, w.charge (σ p) g ^ 2
        ≤ ∑ g ∈ w.forces, w.charge (σ p) g ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro g hg
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
        exact (Finset.mem_sdiff.mp (hτm f hf)).1
      · intro _ _ _
        exact sq_nonneg _
    have h2 : ∑ g ∈ w.ordinaryForces.image τ, w.charge (σ p) g ^ 2
        = ∑ f ∈ w.ordinaryForces, w.charge (σ p) (τ f) ^ 2 :=
      Finset.sum_image (by intro a ha b hb h; exact hτi ha hb h)
    have h3 : ∑ f ∈ w.ordinaryForces, w.charge (σ p) (τ f) ^ 2
        = ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [(hch p hp f hf).1]
    linarith
  -- step 5: sum over p and combine
  have hdark : ∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2
      ≤ ∑ p ∈ w.ordinary, ∑ g ∈ w.forces, w.charge (σ p) g ^ 2 :=
    Finset.sum_le_sum htw
  linarith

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
    mass := fun _ => 1
    mass_nonneg := by intro p; norm_num
    charge := fun p _ => if p = 0 then (1 : ℝ) else 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  norm_num [Result, visibleChargeSq, totalChargeSq, Finset.sum_insert]
