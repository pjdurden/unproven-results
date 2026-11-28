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
/-- Some species carries positive electric charge and is strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, 0 < w.charge a ∧ w.mass a < w.mass w.proton

-- @@ Proof
lemma ms_sum_nonpos (s : Multiset ℤ) : (∀ x ∈ s, x ≤ 0) → s.sum ≤ 0 := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ih h
    rw [Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have hs := ih (fun x hx => h x (Multiset.mem_cons.2 (Or.inr hx)))
    linarith

lemma ms_sum_nonneg (s : Multiset ℝ) : (∀ x ∈ s, 0 ≤ x) → 0 ≤ s.sum := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ih h
    rw [Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have hs := ih (fun x hx => h x (Multiset.mem_cons.2 (Or.inr hx)))
    linarith

lemma width_pos_of_decay (w : World)
    (hT : Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0)) :
    0 < width w w.proton := by
  have hw0 : 0 ≤ width w w.proton :=
    Finset.sum_nonneg (fun F _ => w.rate_nonneg _ _)
  rcases lt_or_eq_of_le hw0 with h | h
  · exact h
  · exfalso
    have hc : survival w w.proton = fun _ => (1 : ℝ) := by
      funext t
      simp [survival, ← h]
    rw [hc] at hT
    have h10 := tendsto_nhds_unique tendsto_const_nhds hT
    norm_num at h10

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨hT, _⟩ := hH
  have hwpos := width_pos_of_decay w hT
  have hex : ∃ F ∈ w.channels, 0 < w.rate w.proton F := by
    by_contra hne
    push_neg at hne
    have hs : ∑ F ∈ w.channels, w.rate w.proton F ≤ 0 := Finset.sum_nonpos hne
    have hp := hwpos
    unfold width at hp
    linarith
  obtain ⟨F, _, hr⟩ := hex
  have hq := w.charge_cons _ _ hr
  rw [w.proton_charge] at hq
  have hk := w.kinematic _ _ hr
  obtain ⟨a, haF, hqa⟩ : ∃ a ∈ F, 0 < w.charge a := by
    by_contra hne
    push_neg at hne
    have hle : (F.map w.charge).sum ≤ 0 := ms_sum_nonpos _ (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
      exact hne b hb)
    linarith
  refine ⟨a, hqa, ?_⟩
  have hle : w.mass a ≤ (F.map w.mass).sum := by
    rw [← Multiset.cons_erase haF, Multiset.map_cons, Multiset.sum_cons]
    have hrest := ms_sum_nonneg ((F.erase a).map w.mass) (by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.1 hx
      exact w.mass_nonneg b)
    linarith
  linarith

/-- A world containing only a stable proton. -/
def oneWorld : World where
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
  rate_nonneg := by
    intro a F
    exact le_rfl
  rate_supp := by
    intro a F _
    rfl
  two_body := by
    intro a F h
    exact absurd h (lt_irrefl _)
  charge_cons := by
    intro a F h
    exact absurd h (lt_irrefl _)
  kinematic := by
    intro a F h
    exact absurd h (lt_irrefl _)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨oneWorld, ?_⟩
  rintro ⟨a, _, h⟩
  exact absurd h (lt_irrefl _)
