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
/-- Mass density carried by the non-ordinary (dark) species. -/
def darkMassDensity (w : World) : ℝ :=
  ∑ q ∈ w.species \ w.ordinary, w.abundance q * w.mass q

def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      (∀ f ∈ w.ordinaryForces, w.charge q f = 0) ∧
      ∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
  w.dmDensity * w.ordinary.inf' w.ordinary_nonempty w.mass ≤ darkMassDensity w ∧
  darkMassDensity w ≤ w.dmDensity * w.ordinary.sup' w.ordinary_nonempty w.mass

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨σ, τ, hσi, hσm, hτi, hτm, hmass, hch, hsum⟩ := h
  have hIsub : w.ordinary.image σ ⊆ w.species \ w.ordinary := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hσm p hp
  have hI : ∑ q ∈ w.ordinary.image σ, w.abundance q = w.dmDensity := by
    rw [Finset.sum_image (by
      intro a ha b hb hab
      exact hσi ha hb hab)]
    exact hsum
  have hrest : ∑ q ∈ (w.species \ w.ordinary) \ w.ordinary.image σ, w.abundance q = 0 := by
    have := Finset.sum_sdiff hIsub (f := w.abundance)
    rw [hI, ← w.dm_def] at this
    linarith
  have hkey : ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      ∃ p ∈ w.ordinary, σ p = q := by
    intro q hq hpos
    by_contra hne
    have hqI : q ∈ (w.species \ w.ordinary) \ w.ordinary.image σ := by
      rw [Finset.mem_sdiff, Finset.mem_image]
      exact ⟨hq, hne⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => w.abundance_nonneg x)).mp hrest q hqI
    linarith
  have hpt : ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      (∀ f ∈ w.ordinaryForces, w.charge q f = 0) ∧
      ∃ p ∈ w.ordinary, w.mass q = w.mass p := by
    intro q hq hpos
    obtain ⟨p, hp, rfl⟩ := hkey q hq hpos
    exact ⟨fun f hf => (hch p hp f hf).2.1, p, hp, hmass p hp⟩
  refine ⟨hpt, ?_, ?_⟩
  · unfold darkMassDensity
    rw [w.dm_def, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q hq
    rcases (w.abundance_nonneg q).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · obtain ⟨-, p, hp, hm⟩ := hpt q hq hpos
      rw [hm]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hp) (w.abundance_nonneg q)
  · unfold darkMassDensity
    rw [w.dm_def, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q hq
    rcases (w.abundance_nonneg q).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · obtain ⟨-, p, hp, hm⟩ := hpt q hq hpos
      rw [hm]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ hp) (w.abundance_nonneg q)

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
  rintro ⟨h, -, -⟩
  have := (h 1 (by decide) (by simp)).1 0 (by simp)
  norm_num at this
