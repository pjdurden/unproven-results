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
/-- Some positively charged species lighter than the proton is absolutely stable:
its survival probability equals 1 at every time. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.n, 0 < w.charge b ∧ w.mass b < 938.272 ∧ ∀ t : ℝ, survival w b t = 1

-- @@ Proof
theorem ms_sum_nonneg {α : Type*} (F : Multiset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (F.map f).sum := by
  refine Multiset.induction_on F ?_ ?_
  · simp
  · intro a s ih
    rw [Multiset.map_cons, Multiset.sum_cons]
    have := hf a
    linarith

theorem le_ms_sum {α : Type*} (F : Multiset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ b ∈ F, f b ≤ (F.map f).sum := by
  refine Multiset.induction_on F ?_ ?_
  · intro b hb
    simp at hb
  · intro a s ih b hb
    rw [Multiset.map_cons, Multiset.sum_cons]
    rcases Multiset.mem_cons.mp hb with h | h
    · subst h
      have := ms_sum_nonneg s f hf
      linarith
    · have h1 := ih b h
      have h2 := hf a
      linarith

theorem ms_sum_nonpos {α : Type*} (F : Multiset α) (f : α → ℤ) :
    (∀ b ∈ F, f b ≤ 0) → (F.map f).sum ≤ 0 := by
  refine Multiset.induction_on F ?_ ?_
  · intro _
    simp
  · intro a s ih h
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    linarith

theorem width_pos (w : World)
    (h : Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0)) :
    0 < width w w.proton := by
  by_contra hle
  push_neg at hle
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : ∀ᶠ t in Filter.atTop, survival w w.proton t < 1 / 2 :=
    h (Iio_mem_nhds hhalf)
  obtain ⟨t, ht1, ht2⟩ := (h1.and (Filter.eventually_ge_atTop (0 : ℝ))).exists
  have h3 : 0 ≤ -(width w w.proton * t) := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hle) ht2]
  have h4 : 1 ≤ survival w w.proton t := by
    have := Real.add_one_le_exp (-(width w w.proton * t))
    unfold survival
    linarith
  linarith

theorem lighter_pos (w : World) (a : Fin w.n) (F : Multiset (Fin w.n))
    (ha : 0 < w.charge a) (hr : 0 < w.rate a F) :
    ∃ c ∈ F, 0 < w.charge c ∧ w.mass c < w.mass a := by
  obtain ⟨c, hcF, hc⟩ : ∃ c ∈ F, 0 < w.charge c := by
    by_contra hno
    push_neg at hno
    have := ms_sum_nonpos F w.charge hno
    rw [w.charge_cons a F hr] at this
    omega
  refine ⟨c, hcF, hc, ?_⟩
  have h1 := le_ms_sum F w.mass w.mass_nonneg c hcF
  have h2 := w.kinematic a F hr
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨hT, -⟩
  have hW := width_pos w hT
  obtain ⟨F, hFc, hFr⟩ : ∃ F ∈ w.channels, 0 < w.rate w.proton F := by
    by_contra hno
    push_neg at hno
    have : width w w.proton ≤ 0 := Finset.sum_nonpos hno
    linarith
  have hp : 0 < w.charge w.proton := by
    rw [w.proton_charge]
    norm_num
  obtain ⟨c, -, hc1, hc2⟩ := lighter_pos w w.proton F hp hFr
  rw [w.proton_mass] at hc2
  have hne : (Finset.univ.filter
      (fun b : Fin w.n => 0 < w.charge b ∧ w.mass b < 938.272)).Nonempty :=
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, hc2⟩⟩
  obtain ⟨b, hbS, hbmin⟩ := Finset.exists_min_image _ w.mass hne
  have hb : 0 < w.charge b ∧ w.mass b < 938.272 := (Finset.mem_filter.mp hbS).2
  refine ⟨b, hb.1, hb.2, ?_⟩
  have hzero : ∀ G, w.rate b G = 0 := by
    intro G
    by_contra hG
    have hpos : 0 < w.rate b G := lt_of_le_of_ne (w.rate_nonneg b G) (Ne.symm hG)
    obtain ⟨d, -, hd1, hd2⟩ := lighter_pos w b G hb.1 hpos
    have hdS : d ∈ Finset.univ.filter
        (fun b : Fin w.n => 0 < w.charge b ∧ w.mass b < 938.272) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, by linarith [hb.2]⟩
    have := hbmin d hdS
    linarith
  intro t
  have hw0 : width w b = 0 := by
    unfold width
    exact Finset.sum_eq_zero (fun G _ => hzero G)
  simp [survival, hw0]

def loneWorld : World where
  n := 1
  mass := fun _ => 938.272
  charge := fun _ => 1
  baryon := fun _ => 1
  proton := 0
  proton_mass := rfl
  proton_charge := rfl
  proton_baryon := rfl
  mass_nonneg := by
    intro a
    norm_num
  channels := ∅
  rate := fun _ _ => 0
  rate_nonneg := fun _ _ => le_rfl
  rate_supp := fun _ _ _ => rfl
  two_body := fun _ _ h => absurd h (lt_irrefl _)
  charge_cons := fun _ _ h => absurd h (lt_irrefl _)
  kinematic := fun _ _ h => absurd h (lt_irrefl _)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨loneWorld, ?_⟩
  rintro ⟨b, _, hb, _⟩
  change (938.272 : ℝ) < 938.272 at hb
  exact lt_irrefl _ hb
