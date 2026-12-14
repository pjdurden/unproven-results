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
/-- Some positively charged species is lighter than the proton, and some species is
lighter than half the proton mass. -/
def Result (w : World) : Prop :=
  (∃ a, 0 < w.charge a ∧ w.mass a < 938.272) ∧ ∃ b, w.mass b < 469.136

-- @@ Proof
theorem wSumNonneg {α : Type*} (f : α → ℝ) (s : Multiset α) :
    (∀ a ∈ s, 0 ≤ f a) → 0 ≤ (s.map f).sum := by
  refine Multiset.induction_on s (by intro _; simp) ?_
  intro a s ih h
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have h1 : 0 ≤ f a := h a (by simp)
  have h2 := ih (fun b hb => h b (by simp [hb]))
  linarith

theorem wSumNonpos {α : Type*} (f : α → ℤ) (s : Multiset α) :
    (∀ a ∈ s, f a ≤ 0) → (s.map f).sum ≤ 0 := by
  refine Multiset.induction_on s (by intro _; simp) ?_
  intro a s ih h
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have h1 : f a ≤ 0 := h a (by simp)
  have h2 := ih (fun b hb => h b (by simp [hb]))
  linarith

theorem exists_pos_of_sum_one {α : Type*} (s : Multiset α) (f : α → ℤ)
    (h : (s.map f).sum = 1) : ∃ a ∈ s, 0 < f a := by
  by_contra hne
  push_neg at hne
  have := wSumNonpos f s hne
  linarith

theorem le_sum_of_mem {α : Type*} (s : Multiset α) (f : α → ℝ)
    (hnn : ∀ a ∈ s, 0 ≤ f a) (x : α) (hx : x ∈ s) : f x ≤ (s.map f).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have := wSumNonneg f t (fun y hy => hnn y (by simp [hy]))
  simp only [Multiset.map_cons, Multiset.sum_cons]
  linarith

theorem exists_le_half {α : Type*} (s : Multiset α) (f : α → ℝ)
    (hnn : ∀ a ∈ s, 0 ≤ f a) (h2 : 2 ≤ Multiset.card s) :
    ∃ b, f b ≤ (s.map f).sum / 2 := by
  have hs : s ≠ 0 := by
    intro h
    rw [h] at h2
    simp at h2
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  have ht : t ≠ 0 := by
    intro h
    rw [h] at h2
    simp at h2
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ht
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hb
  have hu : 0 ≤ (u.map f).sum := wSumNonneg f u (fun x hx => hnn x (by simp [hx]))
  simp only [Multiset.map_cons, Multiset.sum_cons]
  by_cases hab : f a ≤ f b
  · exact ⟨a, by linarith⟩
  · exact ⟨b, by linarith⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, F, -, hr, -⟩
  have hk := w.kinematic _ _ hr
  have hc := w.charge_cons _ _ hr
  have h2 := w.two_body _ _ hr
  rw [w.proton_mass] at hk
  rw [w.proton_charge] at hc
  have hnn : ∀ a ∈ F, 0 ≤ w.mass a := fun a _ => w.mass_nonneg a
  constructor
  · obtain ⟨a, ha, hpos⟩ := exists_pos_of_sum_one F w.charge hc
    exact ⟨a, hpos, lt_of_le_of_lt (le_sum_of_mem F w.mass hnn a ha) hk⟩
  · obtain ⟨b, hb⟩ := exists_le_half F w.mass hnn h2
    exact ⟨b, by linarith⟩

def trivWorld : World where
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
  refine ⟨trivWorld, ?_⟩
  rintro ⟨⟨a, _, ha⟩, _⟩
  exact absurd ha (lt_irrefl _)
