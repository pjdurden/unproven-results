-- @@ Hyp
/-- A toy particle-physics world. It has finitely many particle species, each with a mass
(MeV), an electric charge and a baryon number. Each decay channel `a → F` has a decay
rate. The modelling assumptions are: rates are nonnegative, the set of channels is
finite, decays have at least two bodies, decays conserve charge, and decays are
kinematically allowed. Baryon-number conservation is deliberately NOT assumed. Whether the
proton decays at all is also left open. -/
structure World : Type where
  n : ℕ
  mass : Fin n → ℝ
  charge : Fin n → ℤ
  baryon : Fin n → ℚ
  proton : Fin n
  proton_mass : mass proton = 938.272
  proton_charge : charge proton = 1
  proton_baryon : baryon proton = 1
  mass_nonneg : ∀ a, 0 ≤ mass a
  channels : Finset (Multiset (Fin n))
  rate : Fin n → Multiset (Fin n) → ℝ
  rate_nonneg : ∀ a F, 0 ≤ rate a F
  rate_supp : ∀ a F, F ∉ channels → rate a F = 0
  two_body : ∀ a F, 0 < rate a F → 2 ≤ Multiset.card F
  charge_cons : ∀ a F, 0 < rate a F → (F.map charge).sum = charge a
  kinematic : ∀ a F, 0 < rate a F → (F.map mass).sum < mass a

/-- Total decay width of species `a`. -/
def width (w : World) (a : Fin w.n) : ℝ := ∑ F ∈ w.channels, w.rate a F

/-- Probability that a particle of species `a` has not yet decayed at time `t`. -/
def survival (w : World) (a : Fin w.n) (t : ℝ) : ℝ := Real.exp (-(width w a * t))

/-- Proton decay. Every proton eventually decays: its survival probability tends to 0.
Baryon number is violated: some open proton decay channel changes the total baryon number. -/
def Hypothesis (w : World) : Prop :=
  Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0) ∧
  ∃ F ∈ w.channels, 0 < w.rate w.proton F ∧ (F.map w.baryon).sum ≠ w.baryon w.proton

/-- Species: 0 = proton, 1 = positron, 2 = neutral pion. -/
def exMass : Fin 3 → ℝ := ![938.272, 0.511, 134.977]
def exCharge : Fin 3 → ℤ := ![1, 1, 0]
def exBaryon : Fin 3 → ℚ := ![1, 0, 0]
def exChan : Multiset (Fin 3) := {1, 2}

def exRate (r : ℝ) (a : Fin 3) (F : Multiset (Fin 3)) : ℝ :=
  if a = 0 ∧ F = exChan then r else 0

def exWorld (r : ℝ) (hr : 0 ≤ r) : World where
  n := 3
  mass := exMass
  charge := exCharge
  baryon := exBaryon
  proton := 0
  proton_mass := by simp [exMass]
  proton_charge := by simp [exCharge]
  proton_baryon := by simp [exBaryon]
  mass_nonneg := by
    intro a
    fin_cases a <;> norm_num [exMass]
  channels := {exChan}
  rate := exRate r
  rate_nonneg := by
    intro a F
    unfold exRate
    split_ifs <;> linarith
  rate_supp := by
    intro a F hF
    unfold exRate
    rw [if_neg]
    rintro ⟨_, rfl⟩
    exact hF (Finset.mem_singleton_self _)
  two_body := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · rw [hc.2]
      simp [exChan]
    · exact absurd h (lt_irrefl _)
  charge_cons := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [exChan, exCharge]
    · exact absurd h (lt_irrefl _)
  kinematic := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      norm_num [exChan, exMass]
    · exact absurd h (lt_irrefl _)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨exWorld 1 zero_le_one, ?_, exChan, Finset.mem_singleton_self _, ?_, ?_⟩
  · have hw : width (exWorld 1 zero_le_one) (exWorld 1 zero_le_one).proton = 1 := by
      simp [width, exWorld, exRate]
    unfold survival
    rw [hw]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero
  · simp [exWorld, exRate]
  · simp [exWorld, exChan, exBaryon]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨exWorld 0 le_rfl, ?_⟩
  rintro ⟨_, F, _, hF, _⟩
  simp [exWorld, exRate] at hF

-- @@ Stmt
/-- In this world some species, distinct from and lighter than the proton, carries nonzero
electric charge and never decays: its survival probability is 1 at every time. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.n, s ≠ w.proton ∧ w.mass s < w.mass w.proton ∧ w.charge s ≠ 0 ∧
    ∀ t : ℝ, survival w s t = 1

-- @@ Proof
lemma product_lighter (w : World) {a : Fin w.n} {F : Multiset (Fin w.n)}
    (h : 0 < w.rate a F) {b : Fin w.n} (hb : b ∈ F) : w.mass b < w.mass a := by
  obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hb
  have hk := w.kinematic a _ h
  rw [Multiset.map_cons, Multiset.sum_cons] at hk
  have hG : 0 ≤ (G.map w.mass).sum := by
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    exact w.mass_nonneg y
  linarith

lemma charged_product (w : World) {a : Fin w.n} {F : Multiset (Fin w.n)}
    (h : 0 < w.rate a F) (ha : w.charge a ≠ 0) : ∃ b ∈ F, w.charge b ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply ha
  rw [← w.charge_cons a F h]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  exact hcon y hy

lemma stable_of_rates (w : World) (s : Fin w.n) (h : ∀ F, w.rate s F = 0) (t : ℝ) :
    survival w s t = 1 := by
  unfold survival width
  simp [h]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨_, F, _, hF, _⟩ := hw
  obtain ⟨b, hbF, hb⟩ := charged_product w hF (by simp [w.proton_charge])
  have hbm := product_lighter w hF hbF
  classical
  let S : Finset (Fin w.n) :=
    Finset.univ.filter (fun c => w.charge c ≠ 0 ∧ w.mass c < w.mass w.proton)
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hbm⟩
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S w.mass ⟨b, hbS⟩
  obtain ⟨-, hmq, hmm⟩ := Finset.mem_filter.mp hmS
  have hrate : ∀ G, w.rate m G = 0 := by
    intro G
    by_contra hne
    have hpos : 0 < w.rate m G := lt_of_le_of_ne (w.rate_nonneg m G) (Ne.symm hne)
    obtain ⟨c, hcG, hc⟩ := charged_product w hpos hmq
    have hcm := product_lighter w hpos hcG
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, lt_trans hcm hmm⟩
    have := hmin c hcS
    linarith
  refine ⟨m, ?_, hmm, hmq, stable_of_rates w m hrate⟩
  intro heq
  rw [heq] at hmm
  exact lt_irrefl _ hmm

/-- A world containing only a stable proton. -/
def lone : World where
  n := 1
  mass := fun _ => 938.272
  charge := fun _ => 1
  baryon := fun _ => 1
  proton := 0
  proton_mass := rfl
  proton_charge := rfl
  proton_baryon := rfl
  mass_nonneg := fun _ => by norm_num
  channels := ∅
  rate := fun _ _ => 0
  rate_nonneg := fun _ _ => le_rfl
  rate_supp := fun _ _ _ => rfl
  two_body := fun _ _ h => absurd h (lt_irrefl _)
  charge_cons := fun _ _ h => absurd h (lt_irrefl _)
  kinematic := fun _ _ h => absurd h (lt_irrefl _)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨lone, ?_⟩
  rintro ⟨s, _, hlt, _⟩
  change (938.272 : ℝ) < 938.272 at hlt
  exact lt_irrefl _ hlt
