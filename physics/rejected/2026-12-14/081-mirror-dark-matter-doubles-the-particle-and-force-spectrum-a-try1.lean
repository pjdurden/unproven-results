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
/-- Mirror-sector consequences: the particle spectrum and the force spectrum are at least
doubled, and at most as many non-ordinary species as there are ordinary species carry
any dark matter. -/
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ((w.species \ w.ordinary).filter (fun p => 0 < w.abundance p)).card ≤ w.ordinary.card

-- @@ Proof
lemma double_card {A B : Finset ℕ} (hAB : A ⊆ B) (f : ℕ → ℕ)
    (hf : Set.InjOn f (A : Set ℕ)) (hmap : ∀ a ∈ A, f a ∈ B \ A) :
    2 * A.card ≤ B.card := by
  have himg : (A.image f).card = A.card := Finset.card_image_of_injOn hf
  have hsub : A ∪ A.image f ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hAB h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_sdiff.mp (hmap a ha)).1
  have hint : A ∩ A.image f = ∅ := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
      exact absurd h1 (Finset.mem_sdiff.mp (hmap a ha)).2
    · intro hx
      simp at hx
  have h1 := Finset.card_union_add_card_inter A (A.image f)
  rw [hint, Finset.card_empty, himg] at h1
  have h2 := Finset.card_le_card hsub
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨σ, τ, hσ, hσmem, hτ, hτmem, -, -, hsum⟩
  refine ⟨double_card w.ordinary_sub σ hσ hσmem,
    double_card w.ordinaryForces_sub τ hτ hτmem, ?_⟩
  have hI : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hσmem a ha
  have himg : ∑ p ∈ w.ordinary.image σ, w.abundance p
      = ∑ p ∈ w.ordinary, w.abundance (σ p) :=
    Finset.sum_image (fun a ha b hb h =>
      hσ (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)
  have hsplit := Finset.sum_sdiff hI (f := w.abundance)
  have hrest : ∑ p ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance p = 0 := by
    have := w.dm_def
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => w.abundance_nonneg i)).mp hrest
  have hF : (w.species \ w.ordinary).filter (fun p => 0 < w.abundance p)
      ⊆ w.ordinary.image σ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    by_contra hn
    have h0 := hzero p (Finset.mem_sdiff.mpr ⟨hp.1, hn⟩)
    linarith [hp.2]
  calc _ ≤ (w.ordinary.image σ).card := Finset.card_le_card hF
    _ = w.ordinary.card := Finset.card_image_of_injOn hσ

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
