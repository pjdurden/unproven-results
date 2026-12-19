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
/-- Consequences of a mirror sector: the particle and force content at least doubles, and
some species with positive dark-matter abundance has the mass of a visible species and no
coupling to any visible force. -/
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ∃ q ∈ w.species \ w.ordinary, 0 < w.abundance q ∧
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0

-- @@ Proof
lemma sdiff_card_add_le {s o : Finset ℕ} (hsub : o ⊆ s) :
    (s \ o).card + o.card ≤ s.card := by
  first
  | exact (Finset.card_sdiff_add_card_eq_card hsub).le
  | (rw [Finset.card_sdiff_add_card, Finset.union_eq_left.mpr hsub])
  | (rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega)
  | (rw [Finset.card_sdiff hsub]; have := Finset.card_le_card hsub; omega)

lemma double_card {s o : Finset ℕ} (hsub : o ⊆ s) (g : ℕ → ℕ)
    (hinj : Set.InjOn g (o : Set ℕ)) (hmap : ∀ x ∈ o, g x ∈ s \ o) :
    2 * o.card ≤ s.card := by
  have h1 : o.image g ⊆ s \ o := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hmap p hp
  have h2 : (o.image g).card = o.card := Finset.card_image_of_injOn hinj
  have h3 : (o.image g).card ≤ (s \ o).card := Finset.card_le_card h1
  have h4 := sdiff_card_add_le hsub
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨σ, τ, hσi, hσ, hτi, hτ, hmass, hch, hsum⟩ := hw
  refine ⟨double_card w.ordinary_sub σ hσi hσ,
    double_card w.ordinaryForces_sub τ hτi hτ, ?_⟩
  obtain ⟨p, hp, hpos⟩ : ∃ p ∈ w.ordinary, 0 < w.abundance (σ p) := by
    by_contra hcon
    push_neg at hcon
    have hle : ∑ p ∈ w.ordinary, w.abundance (σ p) ≤ 0 := Finset.sum_nonpos hcon
    have hd := w.dm_pos
    linarith
  exact ⟨σ p, hσ p hp, hpos, ⟨p, hp, hmass p hp⟩,
    fun f hf => (hch p hp f hf).2.1⟩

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
  rintro ⟨-, h, -⟩
  first
  | simp at h
  | norm_num at h
  | exact absurd h (by decide)
