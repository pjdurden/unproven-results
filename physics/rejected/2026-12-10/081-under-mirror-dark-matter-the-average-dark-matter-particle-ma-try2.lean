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
/-- Mass budget of dark matter: if all visible particles have mass in `[m, M]`, then the
abundance-weighted dark mass density lies in `[m * ρ_DM, M * ρ_DM]`, i.e. the mean
dark-matter particle mass lies within the visible mass range. -/
def Result (w : World) : Prop :=
  (∀ M : ℝ, (∀ p ∈ w.ordinary, w.mass p ≤ M) →
      ∑ q ∈ w.species \ w.ordinary, w.abundance q * w.mass q ≤ M * w.dmDensity) ∧
  (∀ m : ℝ, (∀ p ∈ w.ordinary, m ≤ w.mass p) →
      m * w.dmDensity ≤ ∑ q ∈ w.species \ w.ordinary, w.abundance q * w.mass q)

-- @@ Proof
lemma twin_support (w : World) (h : Hypothesis w) :
    ∀ q ∈ w.species \ w.ordinary,
      w.abundance q = 0 ∨ ∃ p ∈ w.ordinary, w.mass q = w.mass p := by
  obtain ⟨σ, τ, hinj, hmem, -, -, hmass, -, hsum⟩ := h
  have hID : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact hmem p hp
  have hI : ∑ q ∈ w.ordinary.image σ, w.abundance q = w.dmDensity := by
    rw [Finset.sum_image hinj]
    exact hsum
  have hsplit := Finset.sum_sdiff hID (f := w.abundance)
  have hzero : ∑ q ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance q = 0 := by
    linarith [w.dm_def]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.abundance_nonneg i)).1 hzero
  intro q hq
  by_cases hqI : q ∈ w.ordinary.image σ
  · right
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hqI
    exact ⟨p, hp, hmass p hp⟩
  · left
    exact hz q (Finset.mem_sdiff.2 ⟨hq, hqI⟩)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have key := twin_support w h
  unfold Result
  refine ⟨?_, ?_⟩
  · intro M hM
    rw [w.dm_def, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    rcases key q hq with h0 | ⟨p, hp, hm⟩
    · rw [h0]; simp
    · rw [hm]
      nlinarith [hM p hp, w.abundance_nonneg q]
  · intro m hm
    rw [w.dm_def, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    rcases key q hq with h0 | ⟨p, hp, hmq⟩
    · rw [h0]; simp
    · rw [hmq]
      nlinarith [hm p hp, w.abundance_nonneg q]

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
    mass_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    charge := fun _ _ => 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨h1, -⟩ := h
  have hb := h1 1 (by
    intro p hp
    dsimp only at hp ⊢
    simp at hp
    subst hp
    norm_num)
  dsimp only at hb
  rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide] at hb
  norm_num at hb
