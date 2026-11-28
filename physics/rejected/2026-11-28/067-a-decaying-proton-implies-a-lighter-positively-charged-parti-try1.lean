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
/-- Some species other than the proton is positively charged and strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, a ≠ w.proton ∧ 0 < w.charge a ∧ w.mass a < w.mass w.proton

-- @@ Proof
lemma sum_nonpos_aux (s : Multiset ℤ) : (∀ x ∈ s, x ≤ 0) → s.sum ≤ 0 := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ih h
    rw [Multiset.sum_cons]
    have h1 : a ≤ 0 := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have h2 : s.sum ≤ 0 := ih (fun x hx => h x (Multiset.mem_cons.mpr (Or.inr hx)))
    linarith

lemma sum_nonneg_aux (s : Multiset ℝ) : (∀ x ∈ s, 0 ≤ x) → 0 ≤ s.sum := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ih h
    rw [Multiset.sum_cons]
    have h1 : 0 ≤ a := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have h2 : 0 ≤ s.sum := ih (fun x hx => h x (Multiset.mem_cons.mpr (Or.inr hx)))
    linarith

lemma exists_pos_of_sum_pos (s : Multiset ℤ) (h : 0 < s.sum) : ∃ x ∈ s, 0 < x := by
  by_contra hc
  push_neg at hc
  have := sum_nonpos_aux s hc
  linarith

lemma le_sum_map {n : ℕ} (f : Fin n → ℝ) (hf : ∀ a, 0 ≤ f a)
    (s : Multiset (Fin n)) (x : Fin n) (hx : x ∈ s) : f x ≤ (s.map f).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.map_cons, Multiset.sum_cons]
  have : 0 ≤ (t.map f).sum := sum_nonneg_aux _ (by
    intro y hy
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hy
    exact hf b)
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, F, _, hpos, _⟩
  have hc := w.charge_cons _ _ hpos
  have hk := w.kinematic _ _ hpos
  rw [w.proton_charge] at hc
  obtain ⟨q, hq, hqpos⟩ := exists_pos_of_sum_pos (F.map w.charge) (by rw [hc]; norm_num)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
  have hle := le_sum_map w.mass w.mass_nonneg F a ha
  have hlt : w.mass a < w.mass w.proton := by linarith
  refine ⟨a, ?_, hqpos, hlt⟩
  intro hap
  rw [hap] at hlt
  exact lt_irrefl _ hlt

/-- A world containing only the proton, with no decay channels. -/
def lonely : World where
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
  refine ⟨lonely, ?_⟩
  rintro ⟨a, _, _, hm⟩
  change (938.272 : ℝ) < 938.272 at hm
  exact lt_irrefl _ hm
