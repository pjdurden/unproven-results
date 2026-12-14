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
/-- An additive quantum number conserved in every decay of the world. -/
def Conserved (w : World) (Φ : Fin w.n → ℚ) : Prop :=
  ∀ a F, 0 < w.rate a F → (F.map Φ).sum = Φ a

/-- The proton has positive total width (finite lifetime), and no conserved additive
quantum number agrees with baryon number plus any multiple of electric charge on all
species no heavier than the proton. -/
def Result (w : World) : Prop :=
  0 < width w w.proton ∧
  ∀ Φ : Fin w.n → ℚ, Conserved w Φ → ∀ c : ℚ,
    ∃ a, w.mass a ≤ w.mass w.proton ∧ Φ a ≠ w.baryon a + c * (w.charge a : ℚ)

-- @@ Proof
lemma sum_map_nonneg' {α : Type*} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (s : Multiset α) :
    0 ≤ (s.map f).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    rw [Multiset.map_cons, Multiset.sum_cons]
    linarith [hf a]

lemma le_sum_map' {α : Type*} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (s : Multiset α) :
    ∀ x ∈ s, f x ≤ (s.map f).sum := by
  refine Multiset.induction_on s ?_ ?_
  · intro x hx
    simp at hx
  · intro a s ih x hx
    rw [Multiset.map_cons, Multiset.sum_cons]
    rcases Multiset.mem_cons.mp hx with h | h
    · subst h
      linarith [sum_map_nonneg' f hf s]
    · linarith [ih x h, hf a]

lemma cast_sum_map' {α : Type*} (Q : α → ℤ) (s : Multiset α) :
    (((s.map Q).sum : ℤ) : ℚ) = (s.map (fun x => (Q x : ℚ))).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp [ih]

lemma width_pos_of_tendsto (w : World)
    (hT : Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0)) :
    0 < width w w.proton := by
  by_contra hW
  push_neg at hW
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : ∀ᶠ t in Filter.atTop, survival w w.proton t < 1 / 2 :=
    hT (Iio_mem_nhds hhalf)
  obtain ⟨t, ht1, ht2⟩ := (h1.and (Filter.eventually_ge_atTop 0)).exists
  have h3 : 1 ≤ survival w w.proton t := by
    unfold survival
    have := Real.add_one_le_exp (-(width w w.proton * t))
    nlinarith
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨hT, F, _, hrate, hB⟩
  refine ⟨width_pos_of_tendsto w hT, ?_⟩
  intro Φ hΦ c
  by_contra hcon
  push_neg at hcon
  have hmem : ∀ x ∈ F, Φ x = w.baryon x + c * (w.charge x : ℚ) := by
    intro x hx
    apply hcon
    have h1 := le_sum_map' w.mass w.mass_nonneg F x hx
    have h2 := w.kinematic _ _ hrate
    linarith
  have hsum : (F.map Φ).sum
      = (F.map w.baryon).sum + c * (((F.map w.charge).sum : ℤ) : ℚ) := by
    rw [Multiset.map_congr rfl hmem, Multiset.sum_map_add, Multiset.sum_map_mul_left,
      cast_sum_map']
  have hp : Φ w.proton = w.baryon w.proton + c * (w.charge w.proton : ℚ) :=
    hcon _ le_rfl
  have hc := w.charge_cons _ _ hrate
  have hcons := hΦ _ _ hrate
  rw [hc] at hsum
  apply hB
  linarith

/-- Counterexample world: the proton decays to a lighter neutral baryon and a positron,
conserving baryon number. -/
def bMass : Fin 3 → ℝ := ![938.272, 900, 0.511]
def bCharge : Fin 3 → ℤ := ![1, 0, 1]
def bBaryon : Fin 3 → ℚ := ![1, 1, 0]
def bChan : Multiset (Fin 3) := {1, 2}

def bRate (a : Fin 3) (F : Multiset (Fin 3)) : ℝ :=
  if a = 0 ∧ F = bChan then 1 else 0

def bWorld : World where
  n := 3
  mass := bMass
  charge := bCharge
  baryon := bBaryon
  proton := 0
  proton_mass := by simp [bMass]
  proton_charge := by simp [bCharge]
  proton_baryon := by simp [bBaryon]
  mass_nonneg := by
    intro a
    fin_cases a <;> norm_num [bMass]
  channels := {bChan}
  rate := bRate
  rate_nonneg := by
    intro a F
    unfold bRate
    split_ifs <;> norm_num
  rate_supp := by
    intro a F hF
    unfold bRate
    rw [if_neg]
    rintro ⟨_, rfl⟩
    exact hF (Finset.mem_singleton_self _)
  two_body := by
    intro a F h
    unfold bRate at h
    split_ifs at h with hc
    · rw [hc.2]
      simp [bChan]
    · exact absurd h (lt_irrefl _)
  charge_cons := by
    intro a F h
    unfold bRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [bChan, bCharge]
    · exact absurd h (lt_irrefl _)
  kinematic := by
    intro a F h
    unfold bRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      norm_num [bChan, bMass]
    · exact absurd h (lt_irrefl _)

lemma bWorld_conserved : Conserved bWorld bBaryon := by
  unfold Conserved
  intro a F h
  change 0 < bRate a F at h
  change (F.map bBaryon).sum = bBaryon a
  unfold bRate at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := hc
    simp [bChan, bBaryon]
  · exact absurd h (lt_irrefl _)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨bWorld, ?_⟩
  rintro ⟨_, h⟩
  obtain ⟨a, _, ha⟩ := h bBaryon bWorld_conserved 0
  apply ha
  simp [bWorld]
