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
/-- Some species strictly lighter than the proton carries baryon number different from its
electric charge (nonzero B - Q). -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.n, w.mass s < w.mass w.proton ∧ w.baryon s ≠ (w.charge s : ℚ)

-- @@ Proof
lemma light_of_mem (w : World) {a : Fin w.n} {F : Multiset (Fin w.n)}
    (hr : 0 < w.rate a F) {s : Fin w.n} (hs : s ∈ F) : w.mass s < w.mass a := by
  obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hs
  have hk := w.kinematic _ _ hr
  rw [Multiset.map_cons, Multiset.sum_cons] at hk
  have hG : 0 ≤ (G.map w.mass).sum := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
    exact w.mass_nonneg b)
  linarith

lemma cast_sum (w : World) (F : Multiset (Fin w.n)) :
    ((F.map w.charge).sum : ℚ) = (F.map (fun s => (w.charge s : ℚ))).sum := by
  refine Multiset.induction_on F ?_ ?_
  · simp
  · intro a G ih
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      Int.cast_add, ih]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨_, F, _, hr, hB⟩ := hH
  by_contra h
  have h' : ∀ s, w.mass s < w.mass w.proton → w.baryon s = (w.charge s : ℚ) := by
    intro s hs
    by_contra hne
    exact h ⟨s, hs, hne⟩
  have hlight : ∀ s ∈ F, w.mass s < w.mass w.proton := fun s hs => light_of_mem w hr hs
  have h1 : (F.map w.baryon).sum = (F.map (fun s => (w.charge s : ℚ))).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl (fun s hs => h' s (hlight s hs)))
  have h2 := cast_sum w F
  have h3 : (F.map w.charge).sum = 1 := (w.charge_cons _ _ hr).trans w.proton_charge
  apply hB
  rw [h1, ← h2, h3, w.proton_baryon, Int.cast_one]

/-- Species: 0 = proton, 1 = heavy charged baryon X, 2 = light neutral boson Y. -/
def bcMass : Fin 3 → ℝ := ![938.272, 900, 10]
def bcCharge : Fin 3 → ℤ := ![1, 1, 0]
def bcBaryon : Fin 3 → ℚ := ![1, 1, 0]

def bcRate (a : Fin 3) (F : Multiset (Fin 3)) : ℝ :=
  if a = 0 ∧ F = exChan then 1 else 0

/-- A world where the proton decays, but conserves baryon number: p → X + Y. -/
def bcWorld : World where
  n := 3
  mass := bcMass
  charge := bcCharge
  baryon := bcBaryon
  proton := 0
  proton_mass := by simp [bcMass]
  proton_charge := by simp [bcCharge]
  proton_baryon := by simp [bcBaryon]
  mass_nonneg := by
    intro a
    fin_cases a <;> norm_num [bcMass]
  channels := {exChan}
  rate := bcRate
  rate_nonneg := by
    intro a F
    unfold bcRate
    split_ifs <;> norm_num
  rate_supp := by
    intro a F hF
    unfold bcRate
    rw [if_neg]
    rintro ⟨_, rfl⟩
    exact hF (Finset.mem_singleton_self _)
  two_body := by
    intro a F h
    unfold bcRate at h
    split_ifs at h with hc
    · rw [hc.2]
      simp [exChan]
    · exact absurd h (lt_irrefl _)
  charge_cons := by
    intro a F h
    unfold bcRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [exChan, bcCharge]
    · exact absurd h (lt_irrefl _)
  kinematic := by
    intro a F h
    unfold bcRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      norm_num [exChan, bcMass]
    · exact absurd h (lt_irrefl _)

lemma bc_eq : ∀ s : Fin 3, bcBaryon s = (bcCharge s : ℚ) := by
  intro s
  fin_cases s <;> norm_num [bcBaryon, bcCharge]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨bcWorld, ?_⟩
  rintro ⟨s, _, hne⟩
  exact hne (bc_eq s)
