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
  ∃ b : Fin w.n, 0 < w.charge b ∧ w.mass b < w.mass w.proton

-- @@ Proof
lemma width_nonneg' (w : World) (a : Fin w.n) : 0 ≤ width w a :=
  Finset.sum_nonneg (fun F _ => w.rate_nonneg a F)

lemma width_pos_of_tendsto (w : World) (a : Fin w.n)
    (h : Filter.Tendsto (survival w a) Filter.atTop (nhds 0)) : 0 < width w a := by
  rcases (width_nonneg' w a).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hs : survival w a = fun _ => (1 : ℝ) := by
      funext t
      simp [survival, ← heq]
    rw [hs] at h
    have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this

lemma exists_open (w : World) (a : Fin w.n) (h : 0 < width w a) :
    ∃ F, 0 < w.rate a F := by
  by_contra hne
  push_neg at hne
  have hz : width w a = 0 := by
    unfold width
    exact Finset.sum_eq_zero (fun F _ => le_antisymm (hne F) (w.rate_nonneg a F))
  linarith

lemma sum_nonpos_aux (s : Multiset ℤ) : (∀ x ∈ s, x ≤ 0) → s.sum ≤ 0 := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ih h
    rw [Multiset.sum_cons]
    have ha : a ≤ 0 := h a (by simp)
    have hs : s.sum ≤ 0 := ih (fun x hx => h x (by simp [hx]))
    linarith

lemma exists_pos_of_sum_pos (s : Multiset ℤ) (h : 0 < s.sum) : ∃ x ∈ s, 0 < x := by
  by_contra hne
  push_neg at hne
  have := sum_nonpos_aux s hne
  linarith

lemma le_sum_aux (s : Multiset ℝ) : (∀ x ∈ s, 0 ≤ x) → ∀ y ∈ s, y ≤ s.sum := by
  refine Multiset.induction_on s ?_ ?_
  · intro _ y hy
    simp at hy
  · intro a s ih h y hy
    rw [Multiset.sum_cons]
    have hnn : 0 ≤ s.sum := Multiset.sum_nonneg (fun x hx => h x (by simp [hx]))
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · linarith
    · have h1 : y ≤ s.sum := ih (fun x hx => h x (by simp [hx])) y hy'
      have ha : 0 ≤ a := h a (by simp)
      linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨F, hF⟩ := exists_open w w.proton (width_pos_of_tendsto w w.proton hH.1)
  have hq : (F.map w.charge).sum = 1 := by
    rw [w.charge_cons _ _ hF, w.proton_charge]
  obtain ⟨q, hqmem, hqpos⟩ :=
    exists_pos_of_sum_pos (F.map w.charge) (by rw [hq]; exact one_pos)
  obtain ⟨b, hbF, rfl⟩ := Multiset.mem_map.mp hqmem
  refine ⟨b, hqpos, ?_⟩
  have hle : w.mass b ≤ (F.map w.mass).sum :=
    le_sum_aux (F.map w.mass) (fun x hx => by
      obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hx
      exact w.mass_nonneg c) (w.mass b) (Multiset.mem_map_of_mem _ hbF)
  have hk := w.kinematic _ _ hF
  linarith

/-- A world containing only a stable proton. -/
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
  rate_nonneg := by
    intro _ _
    exact le_rfl
  rate_supp := by
    intro _ _ _
    rfl
  two_body := by
    intro a F h
    simp at h
  charge_cons := by
    intro a F h
    simp at h
  kinematic := by
    intro a F h
    simp at h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨loneWorld, ?_⟩
  rintro ⟨b, _, hb⟩
  change (938.272 : ℝ) < 938.272 at hb
  exact lt_irrefl _ hb
