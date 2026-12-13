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
/-- Abundance-weighted total mass of the dark (non-ordinary) sector. Divided by the
dark-matter density it is the mean mass of a dark-matter particle. -/
def darkMassMoment (w : World) : ℝ :=
  ∑ d ∈ w.species \ w.ordinary, w.abundance d * w.mass d

/-- The abundance-weighted mean dark-matter particle mass lies between the lightest and
the heaviest visible particle mass. -/
def Result (w : World) : Prop :=
  ∃ a ∈ w.ordinary, ∃ b ∈ w.ordinary,
    w.mass a * w.dmDensity ≤ darkMassMoment w ∧ darkMassMoment w ≤ w.mass b * w.dmDensity

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨σ, τ, hσinj, hσmem, -, -, hmass, -, hsum⟩
  unfold Result darkMassMoment
  -- Step 1: twins lie in the dark sector
  have hTsub : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    exact hσmem p hp
  -- Step 2: twins carry the whole dark-matter density
  have hTsum : ∑ d ∈ w.ordinary.image σ, w.abundance d = w.dmDensity := by
    rw [Finset.sum_image]
    · exact hsum
    · intro x hx y hy h
      exact hσinj hx hy h
  -- Step 3: non-twin dark species have zero abundance
  have hzero : ∀ d ∈ w.species \ w.ordinary, d ∉ w.ordinary.image σ →
      w.abundance d = 0 := by
    have hsplit := Finset.sum_sdiff hTsub (f := w.abundance)
    have hdm := w.dm_def
    have hrest : ∑ d ∈ (w.species \ w.ordinary) \ w.ordinary.image σ,
        w.abundance d = 0 := by
      linarith
    intro d hd hdT
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => w.abundance_nonneg x)).mp hrest d
      (Finset.mem_sdiff.mpr ⟨hd, hdT⟩)
  -- Step 4: reduce the mass moment to a sum over visible partners
  have hmassSum : ∑ d ∈ w.species \ w.ordinary, w.abundance d * w.mass d
      = ∑ p ∈ w.ordinary, w.abundance (σ p) * w.mass p := by
    have hext : ∑ d ∈ w.ordinary.image σ, w.abundance d * w.mass d
        = ∑ d ∈ w.species \ w.ordinary, w.abundance d * w.mass d := by
      apply Finset.sum_subset hTsub
      intro d hd hdT
      rw [hzero d hd hdT, zero_mul]
    rw [← hext, Finset.sum_image]
    · exact Finset.sum_congr rfl (fun p hp => by simp only [hmass p hp])
    · intro x hx y hy h
      exact hσinj hx hy h
  -- Step 5: bound by lightest and heaviest visible masses
  obtain ⟨a, ha, hamin⟩ := w.ordinary.exists_min_image w.mass w.ordinary_nonempty
  obtain ⟨b, hb, hbmax⟩ := w.ordinary.exists_max_image w.mass w.ordinary_nonempty
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · rw [hmassSum, ← hsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    nlinarith [mul_le_mul_of_nonneg_left (hamin p hp) (w.abundance_nonneg (σ p))]
  · rw [hmassSum, ← hsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    nlinarith [mul_le_mul_of_nonneg_left (hbmax p hp) (w.abundance_nonneg (σ p))]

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
    mass_nonneg := by intro p; by_cases h : p = 1 <;> simp [h] <;> norm_num
    charge := fun _ _ => 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  rintro ⟨-, -, b, hb, -, h2⟩
  have hb' : b = 0 := by simpa using hb
  subst hb'
  unfold darkMassMoment at h2
  dsimp only at h2
  rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide] at h2
  norm_num at h2
