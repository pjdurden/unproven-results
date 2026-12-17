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
/-- The number of populated dark species is at most the number of visible species,
which in turn is at most the number of dark species. -/
def Result (w : World) : Prop :=
  ((w.species \ w.ordinary).filter (fun p => 0 < w.abundance p)).card ≤ w.ordinary.card ∧
  w.ordinary.card ≤ (w.species \ w.ordinary).card

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨σ, τ, hinj, hmem, -, -, -, -, hsum⟩ := h
  have hSD : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hmem p hp
  have hcard : (w.ordinary.image σ).card = w.ordinary.card :=
    Finset.card_image_of_injOn hinj
  have hS : ∑ x ∈ w.ordinary.image σ, w.abundance x
      = ∑ p ∈ w.ordinary, w.abundance (σ p) := by
    apply Finset.sum_image
    first
      | exact hinj
      | (intro x hx y hy hxy; exact hinj hx hy hxy)
  have hsplit : ∑ x ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance x
      + ∑ x ∈ w.ordinary.image σ, w.abundance x
      = ∑ x ∈ w.species \ w.ordinary, w.abundance x := Finset.sum_sdiff hSD
  have hrest : ∑ x ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance x = 0 := by
    linarith [hsplit, hS, hsum, w.dm_def]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => w.abundance_nonneg x)).mp hrest
  constructor
  · refine (Finset.card_le_card ?_).trans hcard.le
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hns
    have h0 := hzero x (Finset.mem_sdiff.mpr ⟨hx.1, hns⟩)
    linarith [hx.2]
  · rw [← hcard]
    exact Finset.card_le_card hSD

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
    abundance := fun _ => 1
    abundance_nonneg := by intro p; norm_num
    dmDensity := ∑ p ∈ ({0, 1, 2} : Finset ℕ) \ {0, 1}, (fun _ => (1 : ℝ)) p
    dm_def := rfl
    dm_pos := Finset.sum_pos (fun _ _ => one_pos) ⟨2, by decide⟩ }, ?_⟩
  intro hR
  have h2 := hR.2
  change ({0, 1} : Finset ℕ).card ≤ (({0, 1, 2} : Finset ℕ) \ {0, 1}).card at h2
  exact absurd h2 (by decide)
