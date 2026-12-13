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
/-- Visible forces that act on at least one visible particle. -/
def activeVisibleForces (w : World) : Finset ℕ :=
  w.ordinaryForces.filter (fun f => ∃ p ∈ w.ordinary, w.charge p f ≠ 0)

open Classical in
/-- Non-visible forces that act on at least one dark species and on no visible species. -/
def hiddenDarkForces (w : World) : Finset ℕ :=
  (w.forces \ w.ordinaryForces).filter (fun g =>
    (∃ d ∈ w.species \ w.ordinary, w.charge d g ≠ 0) ∧ ∀ q ∈ w.ordinary, w.charge q g = 0)

/-- Dark matter feels at least as many forces invisible to ordinary matter as there are
visible forces acting on ordinary matter. -/
def Result (w : World) : Prop :=
  (activeVisibleForces w).card ≤ (hiddenDarkForces w).card

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨σ, τ, -, hσ, hτinj, hτ, -, hch, -⟩ := hw
  unfold Result
  apply Finset.card_le_card_of_injOn τ
  · intro f hf
    have hf' : f ∈ activeVisibleForces w := by simpa using hf
    simp only [activeVisibleForces, Finset.mem_filter] at hf'
    obtain ⟨hfo, p, hp, hpf⟩ := hf'
    simp only [hiddenDarkForces, Finset.mem_coe, Finset.mem_filter]
    refine ⟨hτ f hfo, ⟨σ p, hσ p hp, ?_⟩, fun q hq => (hch q hq f hfo).2.2⟩
    rw [(hch p hp f hfo).1]
    exact hpf
  · apply Set.InjOn.mono _ hτinj
    intro f hf
    have hf' : f ∈ activeVisibleForces w := by simpa using hf
    simp only [activeVisibleForces, Finset.mem_filter] at hf'
    exact Finset.mem_coe.mpr hf'.1

def needsWorld : World := {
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
    dm_pos := by norm_num }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨needsWorld, ?_⟩
  intro h
  unfold Result at h
  have hA : 0 ∈ activeVisibleForces needsWorld := by
    simp [activeVisibleForces, needsWorld]
  have hH : hiddenDarkForces needsWorld = ∅ := by
    simp [hiddenDarkForces, needsWorld]
  have hpos : 0 < (activeVisibleForces needsWorld).card := Finset.card_pos.mpr ⟨0, hA⟩
  rw [hH, Finset.card_empty] at h
  omega
