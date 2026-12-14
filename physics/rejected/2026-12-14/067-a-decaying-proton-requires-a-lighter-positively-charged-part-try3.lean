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
/-- The particle spectrum contains a positively charged species lighter than the proton
(938.272 MeV) and some species lighter than half the proton mass (469.136 MeV). -/
def Result (w : World) : Prop :=
  (∃ a, 0 < w.charge a ∧ w.mass a < 938.272) ∧ (∃ b, w.mass b < 469.136)

-- @@ Proof
lemma exists_pos_of_sum_pos {α : Type} (s : Multiset α) (f : α → ℤ)
    (h : 0 < (s.map f).sum) : ∃ a ∈ s, 0 < f a := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h
    by_cases hx : 0 < f x
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨a, ha, hfa⟩ := ih (by omega)
      exact ⟨a, Multiset.mem_cons_of_mem ha, hfa⟩

lemma le_sum_of_mem' {α : Type} (s : Multiset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {a : α} (ha : a ∈ s) : f a ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp at ha
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have hs : 0 ≤ (s.map f).sum := by
      apply Multiset.sum_nonneg
      intro y hy
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
      exact hf z
    rcases Multiset.mem_cons.mp ha with h | h
    · subst h
      linarith
    · have := ih h
      have := hf x
      linarith

lemma card_mul_le_sum' {α : Type} (s : Multiset α) (f : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, c ≤ f x) : (Multiset.card s : ℝ) * c ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    have h1 : c ≤ f x := h x (by simp)
    have h2 := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    have h3 : ((Multiset.card s : ℝ) + 1) * c = (Multiset.card s : ℝ) * c + c := by ring
    rw [h3]
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨_, F, _, hpos, _⟩ := h
  have hk := w.kinematic _ _ hpos
  have hc := w.charge_cons _ _ hpos
  have h2 := w.two_body _ _ hpos
  rw [w.proton_mass] at hk
  rw [w.proton_charge] at hc
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, hqa⟩ := exists_pos_of_sum_pos F w.charge (by rw [hc]; norm_num)
    refine ⟨a, hqa, ?_⟩
    have := le_sum_of_mem' F w.mass w.mass_nonneg ha
    linarith
  · by_contra hcon
    push_neg at hcon
    have hsum := card_mul_le_sum' F w.mass 469.136 (fun x _ => hcon x)
    have hcard : (2 : ℝ) ≤ (Multiset.card F : ℝ) := by exact_mod_cast h2
    nlinarith

/-- A world containing only a stable proton. -/
def loneWorld : World where
  n := 1
  mass := fun _ => (938.272 : ℝ)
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
  refine ⟨loneWorld, ?_⟩
  rintro ⟨⟨a, _, ha⟩, _⟩
  have hm : loneWorld.mass a = 938.272 := rfl
  linarith
