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
/-- There is a positively charged species `b` and a neutral-or-negative species `c`
whose combined mass is below the proton mass. -/
def Result (w : World) : Prop :=
  ∃ b c : Fin w.n, 0 < w.charge b ∧ w.charge c ≤ 0 ∧ w.mass b + w.mass c < w.mass w.proton

-- @@ Proof
theorem sumNonpos {α : Type*} (F : Multiset α) (f : α → ℤ) :
    (∀ x ∈ F, f x ≤ 0) → (F.map f).sum ≤ 0 := by
  refine Multiset.induction_on F ?_ ?_
  · intro _; simp
  · intro a s ih h
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have h2 := ih (fun x hx => h x (Multiset.mem_cons.2 (Or.inr hx)))
    linarith

theorem cardLe {α : Type*} (F : Multiset α) (f : α → ℤ) :
    (∀ x ∈ F, 1 ≤ f x) → ((Multiset.card F : ℕ) : ℤ) ≤ (F.map f).sum := by
  refine Multiset.induction_on F ?_ ?_
  · intro _; simp
  · intro a s ih h
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have h2 := ih (fun x hx => h x (Multiset.mem_cons.2 (Or.inr hx)))
    push_cast
    linarith

theorem sumNonneg {α : Type*} (F : Multiset α) (f : α → ℝ) :
    (∀ x ∈ F, 0 ≤ f x) → 0 ≤ (F.map f).sum := by
  refine Multiset.induction_on F ?_ ?_
  · intro _; simp
  · intro a s ih h
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have h2 := ih (fun x hx => h x (Multiset.mem_cons.2 (Or.inr hx)))
    linarith

theorem pairLe {α : Type*} [DecidableEq α] (F : Multiset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (b c : α) (hb : b ∈ F) (hc : c ∈ F) (hbc : b ≠ c) :
    f b + f c ≤ (F.map f).sum := by
  have hc' : c ∈ F.erase b := (Multiset.mem_erase_of_ne (Ne.symm hbc)).2 hc
  have e1 : F = b ::ₘ (c ::ₘ ((F.erase b).erase c)) := by
    rw [Multiset.cons_erase hc', Multiset.cons_erase hb]
  rw [e1]
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have := sumNonneg ((F.erase b).erase c) f (fun x _ => hf x)
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨hT, -⟩
  have hex : ∃ F ∈ w.channels, 0 < w.rate w.proton F := by
    by_contra hno
    push_neg at hno
    have hw0 : width w w.proton = 0 := by
      unfold width
      exact Finset.sum_eq_zero (fun F hF => le_antisymm (hno F hF) (w.rate_nonneg _ _))
    have hs : survival w w.proton = fun _ => (1:ℝ) := by
      funext t
      simp [survival, hw0]
    rw [hs] at hT
    have := tendsto_nhds_unique tendsto_const_nhds hT
    norm_num at this
  obtain ⟨F, _, hpos⟩ := hex
  have hcard := w.two_body _ _ hpos
  have hch := w.charge_cons _ _ hpos
  rw [w.proton_charge] at hch
  have hkin := w.kinematic _ _ hpos
  have hb : ∃ b ∈ F, 0 < w.charge b := by
    by_contra hno
    push_neg at hno
    have := sumNonpos F w.charge hno
    omega
  have hc : ∃ c ∈ F, w.charge c ≤ 0 := by
    by_contra hno
    push_neg at hno
    have := cardLe F w.charge (fun x hx => by have := hno x hx; omega)
    omega
  obtain ⟨b, hbF, hbpos⟩ := hb
  obtain ⟨c, hcF, hcneg⟩ := hc
  have hbc : b ≠ c := by
    rintro rfl
    omega
  refine ⟨b, c, hbpos, hcneg, ?_⟩
  have := pairLe F w.mass w.mass_nonneg b c hbF hcF hbc
  linarith

/-- A world containing only a stable proton. -/
def W1 : World where
  n := 1
  mass := fun _ => (938.272 : ℝ)
  charge := fun _ => (1 : ℤ)
  baryon := fun _ => (1 : ℚ)
  proton := 0
  proton_mass := rfl
  proton_charge := rfl
  proton_baryon := rfl
  mass_nonneg := by
    intro _
    show (0:ℝ) ≤ 938.272
    norm_num
  channels := ∅
  rate := fun _ _ => (0 : ℝ)
  rate_nonneg := by
    intro _ _
    exact le_rfl
  rate_supp := by
    intro _ _ _
    rfl
  two_body := by
    intro _ _ h
    exact absurd h (lt_irrefl _)
  charge_cons := by
    intro _ _ h
    exact absurd h (lt_irrefl _)
  kinematic := by
    intro _ _ h
    exact absurd h (lt_irrefl _)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨W1, ?_⟩
  rintro ⟨b, c, _, hc, _⟩
  have h1 : (1:ℤ) ≤ 0 := hc
  omega
