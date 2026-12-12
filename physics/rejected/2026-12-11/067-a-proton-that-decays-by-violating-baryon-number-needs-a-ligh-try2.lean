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
/-- Some species lighter than the proton (938.272 MeV) has baryon number different from its
electric charge. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, w.mass a < 938.272 ∧ w.baryon a ≠ (w.charge a : ℚ)

-- @@ Proof
lemma le_sum_map {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Multiset ι) :
    0 ≤ (s.map f).sum ∧ ∀ a ∈ s, f a ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨by linarith [hf b, ih.1], ?_⟩
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | h
    · linarith [ih.1]
    · linarith [ih.2 a h, hf b]

lemma sum_cast_eq {ι : Type} (g : ι → ℚ) (c : ι → ℤ) (s : Multiset ι)
    (h : ∀ a ∈ s, g a = (c a : ℚ)) : (s.map g).sum = (((s.map c).sum : ℤ) : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      Int.cast_add, h b (by simp), ih (fun a ha => h a (by simp [ha]))]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, F, _, hr, hB⟩
  by_contra hcon
  have hall : ∀ a, w.mass a < 938.272 → w.baryon a = (w.charge a : ℚ) := by
    intro a ha
    by_contra hne
    exact hcon ⟨a, ha, hne⟩
  have hk := w.kinematic _ _ hr
  have hq := w.charge_cons _ _ hr
  rw [w.proton_mass] at hk
  rw [w.proton_charge] at hq
  rw [w.proton_baryon] at hB
  have hsum := sum_cast_eq w.baryon w.charge F
    (fun a ha => hall a (lt_of_le_of_lt ((le_sum_map w.mass w.mass_nonneg F).2 a ha) hk))
  rw [hq] at hsum
  exact hB (by simpa using hsum)

/-- Species: 0 = proton, 1 = light charged baryon X, 2 = light neutral meson Y. -/
def altMass : Fin 3 → ℝ := ![938.272, 500, 100]
def altCharge : Fin 3 → ℤ := ![1, 1, 0]
def altBaryon : Fin 3 → ℚ := ![1, 1, 0]
def altChan : Multiset (Fin 3) := {1, 2}

def altRate (a : Fin 3) (F : Multiset (Fin 3)) : ℝ :=
  if a = 0 ∧ F = altChan then 1 else 0

def altWorld : World where
  n := 3
  mass := altMass
  charge := altCharge
  baryon := altBaryon
  proton := 0
  proton_mass := by simp [altMass]
  proton_charge := by simp [altCharge]
  proton_baryon := by simp [altBaryon]
  mass_nonneg := by
    intro a
    fin_cases a <;> norm_num [altMass]
  channels := {altChan}
  rate := altRate
  rate_nonneg := by
    intro a F
    unfold altRate
    split_ifs <;> norm_num
  rate_supp := by
    intro a F hF
    unfold altRate
    rw [if_neg]
    rintro ⟨_, rfl⟩
    exact hF (Finset.mem_singleton_self _)
  two_body := by
    intro a F h
    unfold altRate at h
    split_ifs at h with hc
    · rw [hc.2]
      simp [altChan]
    · exact absurd h (lt_irrefl _)
  charge_cons := by
    intro a F h
    unfold altRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [altChan, altCharge]
    · exact absurd h (lt_irrefl _)
  kinematic := by
    intro a F h
    unfold altRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      norm_num [altChan, altMass]
    · exact absurd h (lt_irrefl _)

lemma alt_BQ : ∀ a : Fin 3, altBaryon a = (altCharge a : ℚ) := by
  intro a
  fin_cases a <;> simp [altBaryon, altCharge]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨altWorld, ?_⟩
  rintro ⟨a, -, hne⟩
  exact hne (alt_BQ a)
