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
/-- The total squared gauge coupling of the whole world is at least twice the total squared
coupling of the visible block (ordinary species under ordinary forces). -/
def Result (w : World) : Prop :=
  2 * ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, w.charge x.1 x.2 ^ 2 ≤
    ∑ x ∈ w.species ×ˢ w.forces, w.charge x.1 x.2 ^ 2

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨σ, τ, hσi, hσm, hτi, hτm, -, hch, -⟩
  unfold Result
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (σ x.1, τ x.2))
      ((w.ordinary ×ˢ w.ordinaryForces : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
    rw [Finset.mem_coe, Finset.mem_product] at ha hb
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨hσi ha.1 hb.1 heq.1, hτi ha.2 hb.2 heq.2⟩
  have hMsum :
      ∑ x ∈ (w.ordinary ×ˢ w.ordinaryForces).image (fun x : ℕ × ℕ => (σ x.1, τ x.2)),
          w.charge x.1 x.2 ^ 2
        = ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, w.charge x.1 x.2 ^ 2 := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      rintro ⟨p, f⟩ hpf
      rw [Finset.mem_product] at hpf
      show w.charge (σ p) (τ f) ^ 2 = w.charge p f ^ 2
      rw [(hch p hpf.1 f hpf.2).1]
    · intro a ha b hb e
      exact hinj ha hb e
  have hdisj : Disjoint (w.ordinary ×ˢ w.ordinaryForces)
      ((w.ordinary ×ˢ w.ordinaryForces).image (fun x : ℕ × ℕ => (σ x.1, τ x.2))) := by
    rw [Finset.disjoint_left]
    rintro ⟨p, f⟩ hv hm
    rw [Finset.mem_image] at hm
    obtain ⟨⟨a, b⟩, hab, he⟩ := hm
    rw [Finset.mem_product] at hab hv
    simp only [Prod.mk.injEq] at he
    have hs := Finset.mem_sdiff.1 (hσm a hab.1)
    rw [he.1] at hs
    exact hs.2 hv.1
  have hsub : (w.ordinary ×ˢ w.ordinaryForces) ∪
      (w.ordinary ×ˢ w.ordinaryForces).image (fun x : ℕ × ℕ => (σ x.1, τ x.2))
        ⊆ w.species ×ˢ w.forces := by
    intro x hx
    rcases Finset.mem_union.1 hx with hv | hm
    · rw [Finset.mem_product] at hv
      exact Finset.mem_product.2 ⟨w.ordinary_sub hv.1, w.ordinaryForces_sub hv.2⟩
    · rw [Finset.mem_image] at hm
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hm
      rw [Finset.mem_product] at hab
      exact Finset.mem_product.2
        ⟨(Finset.mem_sdiff.1 (hσm a hab.1)).1, (Finset.mem_sdiff.1 (hτm b hab.2)).1⟩
  calc 2 * ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, w.charge x.1 x.2 ^ 2
      = ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, w.charge x.1 x.2 ^ 2
        + ∑ x ∈ (w.ordinary ×ˢ w.ordinaryForces).image (fun x : ℕ × ℕ => (σ x.1, τ x.2)),
            w.charge x.1 x.2 ^ 2 := by rw [hMsum]; ring
    _ = ∑ x ∈ (w.ordinary ×ˢ w.ordinaryForces) ∪
          (w.ordinary ×ˢ w.ordinaryForces).image (fun x : ℕ × ℕ => (σ x.1, τ x.2)),
            w.charge x.1 x.2 ^ 2 := (Finset.sum_union hdisj).symm
    _ ≤ ∑ x ∈ w.species ×ˢ w.forces, w.charge x.1 x.2 ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => sq_nonneg _)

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
    charge := fun p _ => 1 - (p : ℝ)
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  intro h
  change 2 * ∑ x ∈ ({0} : Finset ℕ) ×ˢ ({0} : Finset ℕ), (1 - (x.1 : ℝ)) ^ 2 ≤
    ∑ x ∈ ({0, 1} : Finset ℕ) ×ˢ ({0} : Finset ℕ), (1 - (x.1 : ℝ)) ^ 2 at h
  rw [Finset.sum_product, Finset.sum_product] at h
  norm_num at h
