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
open Classical in
/-- Dark forces: non-visible forces under which every visible species is neutral,
so that no visible probe can feel them. -/
def darkForces (w : World) : Finset ℕ :=
  (w.forces \ w.ordinaryForces).filter (fun g => ∀ p ∈ w.ordinary, w.charge p g = 0)

/-- The total squared coupling of dark species to dark forces is at least the total squared
coupling of visible species to visible forces. -/
def Result (w : World) : Prop :=
  ∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, (w.charge p f) ^ 2 ≤
  ∑ q ∈ w.species \ w.ordinary, ∑ g ∈ darkForces w, (w.charge q g) ^ 2

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨σ, τ, hσi, hσm, hτi, hτm, _, hch, _⟩
  unfold Result
  have hL : ∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, (w.charge p f) ^ 2
      = ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, (w.charge x.1 x.2) ^ 2 := by
    rw [Finset.sum_product]
  have hR : ∑ q ∈ w.species \ w.ordinary, ∑ g ∈ darkForces w, (w.charge q g) ^ 2
      = ∑ y ∈ (w.species \ w.ordinary) ×ˢ darkForces w, (w.charge y.1 y.2) ^ 2 := by
    rw [Finset.sum_product]
  have step1 : ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, (w.charge x.1 x.2) ^ 2
      = ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, (w.charge (σ x.1) (τ x.2)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_product] at hx
    rw [(hch x.1 hx.1 x.2 hx.2).1]
  have step2 : ∑ y ∈ (w.ordinary ×ˢ w.ordinaryForces).image
        (fun x : ℕ × ℕ => (σ x.1, τ x.2)), (w.charge y.1 y.2) ^ 2
      = ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, (w.charge (σ x.1) (τ x.2)) ^ 2 := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    have hx' := Finset.mem_product.mp hx
    have hy' := Finset.mem_product.mp hy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (hσi hx'.1 hy'.1 hxy.1) (hτi hx'.2 hy'.2 hxy.2)
  have hsub : (w.ordinary ×ˢ w.ordinaryForces).image (fun x : ℕ × ℕ => (σ x.1, τ x.2))
      ⊆ (w.species \ w.ordinary) ×ˢ darkForces w := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Finset.mem_product] at hx
    rw [Finset.mem_product]
    refine ⟨hσm x.1 hx.1, ?_⟩
    unfold darkForces
    rw [Finset.mem_filter]
    exact ⟨hτm x.2 hx.2, fun p hp => (hch p hp x.2 hx.2).2.2⟩
  rw [hL, hR, step1, ← step2]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro i _ _
  positivity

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
  simp [Result, darkForces] at h
  try norm_num at h
