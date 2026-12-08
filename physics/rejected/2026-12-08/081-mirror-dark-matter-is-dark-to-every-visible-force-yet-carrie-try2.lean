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
/-- Dark matter is dark yet interacting: every abundant non-ordinary species has zero
coupling to every ordinary force, while for every ordinary particle and ordinary force
there is a non-ordinary force, felt by no ordinary species, under which some dark species
carries exactly the same coupling. -/
def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      ∀ f ∈ w.ordinaryForces, w.charge q f = 0) ∧
  (∀ p ∈ w.ordinary, ∀ f ∈ w.ordinaryForces, ∃ g ∈ w.forces \ w.ordinaryForces,
      (∀ r ∈ w.ordinary, w.charge r g = 0) ∧
      ∃ q ∈ w.species \ w.ordinary, w.charge q g = w.charge p f)

-- @@ Proof
theorem twin_of_abundant (w : World) (σ : ℕ → ℕ)
    (hinj : Set.InjOn σ (w.ordinary : Set ℕ))
    (hmap : ∀ p ∈ w.ordinary, σ p ∈ w.species \ w.ordinary)
    (hsum : ∑ p ∈ w.ordinary, w.abundance (σ p) = w.dmDensity) :
    ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q → ∃ p ∈ w.ordinary, σ p = q := by
  intro q hq hpos
  by_contra hne
  push_neg at hne
  have hT : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hmap p hp
  have himg : ∑ x ∈ w.ordinary.image σ, w.abundance x
      = ∑ p ∈ w.ordinary, w.abundance (σ p) :=
    Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)
  have hsplit := Finset.sum_sdiff hT (f := w.abundance)
  have hdm := w.dm_def
  have hzero : ∑ x ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance x = 0 := by
    linarith
  have hqin : q ∈ (w.species \ w.ordinary) \ w.ordinary.image σ := by
    refine Finset.mem_sdiff.mpr ⟨hq, ?_⟩
    intro hx
    obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hx
    exact hne p hp hpq
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => w.abundance_nonneg x)).mp hzero q hqin
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨σ, τ, hσinj, hσmap, hτinj, hτmap, hmass, hcharge, hsum⟩
  refine ⟨?_, ?_⟩
  · intro q hq hpos f hf
    obtain ⟨p, hp, rfl⟩ := twin_of_abundant w σ hσinj hσmap hsum q hq hpos
    exact (hcharge p hp f hf).2.1
  · intro p hp f hf
    exact ⟨τ f, hτmap f hf, fun r hr => (hcharge r hr f hf).2.2,
      σ p, hσmap p hp, (hcharge p hp f hf).1⟩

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
    charge := fun _ _ => 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  rintro ⟨-, h⟩
  obtain ⟨g, hg, -⟩ := h 0 (by simp) 0 (by simp)
  simp at hg
