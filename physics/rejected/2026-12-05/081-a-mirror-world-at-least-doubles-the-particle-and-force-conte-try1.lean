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
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ∑ p ∈ w.ordinary, w.mass p ≤ ∑ p ∈ w.species \ w.ordinary, w.mass p

-- @@ Proof
lemma double_card {s t : Finset ℕ} (hst : s ⊆ t) (g : ℕ → ℕ)
    (hg : Set.InjOn g (s : Set ℕ)) (hmap : ∀ x ∈ s, g x ∈ t \ s) :
    2 * s.card ≤ t.card := by
  have hsub : s.image g ⊆ t \ s := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hmap p hp
  have hcard : (s.image g).card = s.card := Finset.card_image_of_injOn hg
  have hle : s.card ≤ (t \ s).card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hdiff : (t \ s).card + s.card = t.card := by
    first
    | exact Finset.card_sdiff_add_card_eq_card hst
    | (have h := Finset.card_sdiff_add_card_inter t s
       rw [Finset.inter_eq_right.mpr hst] at h
       exact h)
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨σ, τ, hσi, hσm, hτi, hτm, hmass, -, -⟩
  have hsub : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hσm p hp
  have hmsum : ∑ p ∈ w.ordinary, w.mass p = ∑ x ∈ w.ordinary.image σ, w.mass x := by
    first
    | rw [Finset.sum_image hσi]
    | rw [Finset.sum_image (fun a ha b hb h => hσi ha hb h)]
    exact Finset.sum_congr rfl (fun p hp => (hmass p hp).symm)
  have hmle : ∑ x ∈ w.ordinary.image σ, w.mass x ≤ ∑ p ∈ w.species \ w.ordinary, w.mass p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => w.mass_nonneg i)
  refine ⟨double_card w.ordinary_sub σ hσi hσm,
    double_card w.ordinaryForces_sub τ hτi hτm, ?_⟩
  rw [hmsum]
  exact hmle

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
  have h1 := h.1
  change 2 * ({0, 1} : Finset ℕ).card ≤ ({0, 1, 2} : Finset ℕ).card at h1
  rw [show ({0, 1} : Finset ℕ).card = 2 from by decide,
    show ({0, 1, 2} : Finset ℕ).card = 3 from by decide] at h1
  omega
