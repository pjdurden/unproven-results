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
/-- Some single dark species carries at least a `1/N` share of the dark-matter density,
where `N` is the number of visible species; that species has the mass of a visible
particle and no charge under any visible force. -/
def Result (w : World) : Prop :=
  ∃ q ∈ w.species \ w.ordinary,
    w.dmDensity / (w.ordinary.card : ℝ) ≤ w.abundance q ∧
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨σ, τ, _hσinj, hσmem, _hτinj, _hτmem, hmass, hcharge, hsum⟩ := h
  have hN : (0 : ℝ) < (w.ordinary.card : ℝ) := by
    exact_mod_cast w.ordinary_nonempty.card_pos
  by_contra hcon
  unfold Result at hcon
  have hlt : ∀ p ∈ w.ordinary,
      w.abundance (σ p) < w.dmDensity / (w.ordinary.card : ℝ) := by
    intro p hp
    by_contra hge
    push_neg at hge
    exact hcon ⟨σ p, hσmem p hp, hge, ⟨p, hp, hmass p hp⟩,
      fun f hf => (hcharge p hp f hf).2.1⟩
  have hsumlt := Finset.sum_lt_sum_of_nonempty w.ordinary_nonempty hlt
  have key : (w.ordinary.card : ℝ) * (w.dmDensity / (w.ordinary.card : ℝ))
      = w.dmDensity := by
    field_simp [hN.ne']
  rw [hsum, Finset.sum_const, nsmul_eq_mul, key] at hsumlt
  exact lt_irrefl _ hsumlt

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{
    species := {0, 1, 2}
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
    abundance := fun p => if p = 0 then (0 : ℝ) else 1
    abundance_nonneg := by intro p; by_cases h : p = 0 <;> simp [h]
    dmDensity := 2
    dm_def := by
      rw [show ({0, 1, 2} : Finset ℕ) \ {0} = {1, 2} from by decide]
      norm_num
    dm_pos := by norm_num }, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨q, hq, hab, -, -⟩ := h
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    simp at hq
  simp [hq0] at hab <;> norm_num at hab
