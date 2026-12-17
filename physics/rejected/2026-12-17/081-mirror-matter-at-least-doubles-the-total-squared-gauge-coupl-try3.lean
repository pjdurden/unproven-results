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
/-- The squared couplings summed over all species and all forces are at least twice the
squared couplings summed over visible species and visible forces. -/
def Result (w : World) : Prop :=
  2 * (∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2)
    ≤ ∑ p ∈ w.species, ∑ f ∈ w.forces, w.charge p f ^ 2

-- @@ Proof
lemma double_le (g : ℕ × ℕ → ℝ) (A B S : Finset (ℕ × ℕ)) (hd : Disjoint A B)
    (hs : A ∪ B ⊆ S) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ A, g x + ∑ x ∈ B, g x ≤ ∑ x ∈ S, g x := by
  rw [← Finset.sum_union hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hg x)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨σ, τ, hσi, hσ, hτi, hτ, -, hc, -⟩ := hw
  unfold Result
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (σ x.1, τ x.2))
      ((w.ordinary ×ˢ w.ordinaryForces : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    rw [Finset.mem_coe, Finset.mem_product] at hab hcd
    have e1 : σ a = σ c := congrArg Prod.fst h
    have e2 : τ b = τ d := congrArg Prod.snd h
    have h1 : a = c := hσi hab.1 hcd.1 e1
    have h2 : b = d := hτi hab.2 hcd.2 e2
    rw [h1, h2]
  have hdisj : Disjoint (w.ordinary ×ˢ w.ordinaryForces)
      ((w.ordinary ×ˢ w.ordinaryForces).image (fun x : ℕ × ℕ => (σ x.1, τ x.2))) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hab hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := hmem
    rw [Finset.mem_product] at hab hcd
    have h1 : σ c = a := congrArg Prod.fst heq
    have hn := (Finset.mem_sdiff.mp (hσ c hcd.1)).2
    rw [h1] at hn
    exact hn hab.1
  have hsub : (w.ordinary ×ˢ w.ordinaryForces) ∪
      (w.ordinary ×ˢ w.ordinaryForces).image (fun x : ℕ × ℕ => (σ x.1, τ x.2))
      ⊆ w.species ×ˢ w.forces := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [Finset.mem_product] at hx ⊢
      exact ⟨w.ordinary_sub hx.1, w.ordinaryForces_sub hx.2⟩
    · rw [Finset.mem_image] at hx
      obtain ⟨⟨c, d⟩, hcd, rfl⟩ := hx
      rw [Finset.mem_product] at hcd ⊢
      exact ⟨(Finset.mem_sdiff.mp (hσ c hcd.1)).1, (Finset.mem_sdiff.mp (hτ d hcd.2)).1⟩
  have himg : ∑ x ∈ (w.ordinary ×ˢ w.ordinaryForces).image
        (fun x : ℕ × ℕ => (σ x.1, τ x.2)), w.charge x.1 x.2 ^ 2
      = ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, w.charge x.1 x.2 ^ 2 := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    rintro ⟨c, d⟩ hcd
    rw [Finset.mem_product] at hcd
    show w.charge (σ c) (τ d) ^ 2 = w.charge c d ^ 2
    rw [(hc c hcd.1 d hcd.2).1]
  have key : ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, w.charge x.1 x.2 ^ 2
      + ∑ x ∈ (w.ordinary ×ˢ w.ordinaryForces).image
          (fun x : ℕ × ℕ => (σ x.1, τ x.2)), w.charge x.1 x.2 ^ 2
      ≤ ∑ x ∈ w.species ×ˢ w.forces, w.charge x.1 x.2 ^ 2 :=
    double_le (fun x : ℕ × ℕ => w.charge x.1 x.2 ^ 2) _ _ _ hdisj hsub
      (fun x => sq_nonneg _)
  have e1 : ∑ p ∈ w.ordinary, ∑ f ∈ w.ordinaryForces, w.charge p f ^ 2
      = ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, w.charge x.1 x.2 ^ 2 := by
    first
      | rw [Finset.sum_product]
      | simp only [Finset.sum_product]
  have e2 : ∑ p ∈ w.species, ∑ f ∈ w.forces, w.charge p f ^ 2
      = ∑ x ∈ w.species ×ˢ w.forces, w.charge x.1 x.2 ^ 2 := by
    first
      | rw [Finset.sum_product]
      | simp only [Finset.sum_product]
  rw [e1, e2]
  linarith [key, himg]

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
    charge := fun p _ => if p = 0 then (1 : ℝ) else 0
    abundance := fun p => if p = 1 then (1 : ℝ) else 0
    abundance_nonneg := by intro p; by_cases h : p = 1 <;> simp [h]
    dmDensity := 1
    dm_def := by
      rw [show ({0, 1} : Finset ℕ) \ {0} = {1} from by decide]
      simp
    dm_pos := by norm_num }, ?_⟩
  unfold Result
  show ¬ (2 * (∑ p ∈ ({0} : Finset ℕ), ∑ f ∈ ({0} : Finset ℕ),
      (if p = 0 then (1 : ℝ) else 0) ^ 2)
    ≤ ∑ p ∈ ({0, 1} : Finset ℕ), ∑ f ∈ ({0} : Finset ℕ),
      (if p = 0 then (1 : ℝ) else 0) ^ 2)
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  norm_num
