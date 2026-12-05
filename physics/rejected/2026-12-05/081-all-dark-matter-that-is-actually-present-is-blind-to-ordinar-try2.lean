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
  ∀ p ∈ w.species \ w.ordinary, 0 < w.abundance p →
    (∀ f ∈ w.ordinaryForces, w.charge p f = 0) ∧
    ∃ q ∈ w.ordinary, w.mass p = w.mass q ∧
      ∀ f ∈ w.ordinaryForces, ∃ g ∈ w.forces \ w.ordinaryForces, w.charge p g = w.charge q f

-- @@ Proof
theorem twin_of_pos (w : World) (σ : ℕ → ℕ)
    (hinj : Set.InjOn σ (w.ordinary : Set ℕ))
    (hmap : ∀ p ∈ w.ordinary, σ p ∈ w.species \ w.ordinary)
    (hsum : ∑ p ∈ w.ordinary, w.abundance (σ p) = w.dmDensity)
    (p : ℕ) (hp : p ∈ w.species \ w.ordinary) (hpos : 0 < w.abundance p) :
    ∃ q ∈ w.ordinary, σ q = p := by
  by_contra hne
  push_neg at hne
  have hsub : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact hmap q hq
  have himg : ∑ x ∈ w.ordinary.image σ, w.abundance x
      = ∑ q ∈ w.ordinary, w.abundance (σ q) := by
    apply Finset.sum_image
    intro a ha b hb h
    exact hinj (by simpa using ha) (by simpa using hb) h
  have hsplit : ∑ x ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance x
      + ∑ x ∈ w.ordinary.image σ, w.abundance x
      = ∑ x ∈ w.species \ w.ordinary, w.abundance x := Finset.sum_sdiff hsub
  have hpmem : p ∈ (w.species \ w.ordinary) \ w.ordinary.image σ := by
    rw [Finset.mem_sdiff]
    refine ⟨hp, ?_⟩
    intro hx
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hx
    exact hne q hq hqp
  have hle : w.abundance p
      ≤ ∑ x ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance x :=
    Finset.single_le_sum (fun x _ => w.abundance_nonneg x) hpmem
  have hdm := w.dm_def
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨σ, τ, hσi, hσm, hτi, hτm, hmass, hch, hsum⟩ p hp hpos
  obtain ⟨q, hq, rfl⟩ := twin_of_pos w σ hσi hσm hsum p hp hpos
  exact ⟨fun f hf => (hch q hq f hf).2.1, q, hq, hmass q hq,
    fun f hf => ⟨τ f, hτm f hf, (hch q hq f hf).1⟩⟩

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
    charge := fun _ _ => 1
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  intro h
  have h1 := (h 1 (by decide) (by norm_num)).1 0 (by simp)
  norm_num at h1
