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
/-- The dark sector is at least as rich as the visible one (in species and in forces),
yet all dark matter is carried by at most `|ordinary|` dark species, each with a visible
mass, and every other dark species is cosmologically empty. -/
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ∃ S ⊆ w.species \ w.ordinary,
    S.card ≤ w.ordinary.card ∧
    (∀ q ∈ S, ∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∑ q ∈ S, w.abundance q = w.dmDensity ∧
    ∀ q ∈ (w.species \ w.ordinary) \ S, w.abundance q = 0

-- @@ Proof
lemma two_card_le {s t : Finset ℕ} (hst : s ⊆ t) (f : ℕ → ℕ)
    (hf : Set.InjOn f (s : Set ℕ)) (hmap : ∀ x ∈ s, f x ∈ t \ s) :
    2 * s.card ≤ t.card := by
  have h1 : (s.image f).card = s.card := Finset.card_image_of_injOn hf
  have h2 : s.image f ⊆ t \ s := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hmap x hx
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_sdiff_add_card_eq_card hst
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨σ, τ, hσi, hσm, hτi, hτm, hmass, -, hsum⟩ := h
  have hS : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hσm x hx
  have hinj : ∀ x ∈ w.ordinary, ∀ y ∈ w.ordinary, σ x = σ y → x = y :=
    fun x hx y hy hxy => hσi hx hy hxy
  have hSsum : ∑ q ∈ w.ordinary.image σ, w.abundance q = w.dmDensity := by
    rw [Finset.sum_image hinj]
    exact hsum
  refine ⟨two_card_le w.ordinary_sub σ hσi hσm,
    two_card_le w.ordinaryForces_sub τ hτi hτm,
    w.ordinary.image σ, hS, Finset.card_image_le, ?_, hSsum, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨p, hp, hmass p hp⟩
  · intro q hq
    have hsd : ∑ q ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance q
        + ∑ q ∈ w.ordinary.image σ, w.abundance q
        = ∑ q ∈ w.species \ w.ordinary, w.abundance q := Finset.sum_sdiff hS
    have h0 : ∑ q ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance q = 0 := by
      linarith [w.dm_def]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.abundance_nonneg i)] at h0
    exact h0 q hq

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
  simp at h
