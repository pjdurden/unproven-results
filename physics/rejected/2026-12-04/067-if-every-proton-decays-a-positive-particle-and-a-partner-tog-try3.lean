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
/-- There is a positively charged species `a` and a second species `b` (possibly equal to
`a`) whose masses together are below the proton mass of 938.272 MeV. -/
def Result (w : World) : Prop :=
  ∃ a b : Fin w.n, 0 < w.charge a ∧ w.mass a + w.mass b < 938.272

-- @@ Proof
lemma width_pos (w : World)
    (h : Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0)) :
    0 < width w w.proton := by
  by_contra hle
  push_neg at hle
  have h1 : ∀ᶠ t in Filter.atTop, survival w w.proton t < 1 :=
    h.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨t, ht1, ht0⟩ := (h1.and (Filter.eventually_ge_atTop 0)).exists
  unfold survival at ht1
  have hx : 0 ≤ -(width w w.proton * t) := by nlinarith
  linarith [Real.add_one_le_exp (-(width w w.proton * t))]

lemma exists_channel (w : World) (h : 0 < width w w.proton) :
    ∃ F ∈ w.channels, 0 < w.rate w.proton F := by
  by_contra hn
  push_neg at hn
  have hs : width w w.proton ≤ 0 := by
    unfold width
    exact Finset.sum_nonpos hn
  linarith

lemma msum_nonneg {α : Type} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (s : Multiset α) :
    0 ≤ (s.map f).sum := by
  refine Multiset.induction_on s (by simp) ?_
  intro a s ih
  rw [Multiset.map_cons, Multiset.sum_cons]
  linarith [hf a]

lemma msum_nonpos_int {α : Type} (f : α → ℤ) (s : Multiset α) :
    (∀ x ∈ s, f x ≤ 0) → (s.map f).sum ≤ 0 := by
  refine Multiset.induction_on s (fun _ => by simp) ?_
  intro a s ih h
  rw [Multiset.map_cons, Multiset.sum_cons]
  have h1 : f a ≤ 0 := h a (by simp)
  have h2 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
  linarith

lemma pair_le {α : Type} [DecidableEq α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (a b : α) (s : Multiset α) (ha : a ∈ s) (hb : b ∈ s.erase a) :
    f a + f b ≤ (s.map f).sum := by
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons]
  have hb' : f b ≤ ((s.erase a).map f).sum := by
    rw [← Multiset.cons_erase hb, Multiset.map_cons, Multiset.sum_cons]
    linarith [msum_nonneg f hf ((s.erase a).erase b)]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨hT, -⟩
  have hW := width_pos w hT
  obtain ⟨F, _, hr⟩ := exists_channel w hW
  have hc := w.charge_cons _ _ hr
  rw [w.proton_charge] at hc
  obtain ⟨a, ha, hapos⟩ : ∃ a ∈ F, 0 < w.charge a := by
    by_contra hneg
    push_neg at hneg
    have hs := msum_nonpos_int w.charge F hneg
    omega
  have hcard := w.two_body _ _ hr
  have hcard' : 0 < Multiset.card (F.erase a) := by
    rw [Multiset.card_erase_of_mem ha]
    try simp only [Nat.pred_eq_sub_one]
    omega
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hcard'
  have hk := w.kinematic _ _ hr
  have hp := pair_le w.mass w.mass_nonneg a b F ha hb
  have hm := w.proton_mass
  exact ⟨a, b, hapos, by linarith⟩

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
  mass_nonneg := fun _ => by norm_num
  channels := ∅
  rate := fun _ _ => 0
  rate_nonneg := fun _ _ => le_rfl
  rate_supp := fun _ _ _ => rfl
  two_body := fun _ _ h => absurd h (lt_irrefl _)
  charge_cons := fun _ _ h => absurd h (lt_irrefl _)
  kinematic := fun _ _ h => absurd h (lt_irrefl _)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨oneWorld, ?_⟩
  rintro ⟨a, b, _, h⟩
  change (938.272 : ℝ) + 938.272 < 938.272 at h
  norm_num at h
