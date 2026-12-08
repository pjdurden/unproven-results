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
/-- Some positively charged species, strictly lighter than the proton, never decays. -/
def Result (w : World) : Prop :=
  ∃ x : Fin w.n, 0 < w.charge x ∧ w.mass x < w.mass w.proton ∧
    ∀ t : ℝ, survival w x t = 1

-- @@ Proof
lemma msum_nonpos {α : Type} (s : Multiset α) (f : α → ℤ) (h : ∀ i ∈ s, f i ≤ 0) :
    (s.map f).sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    linarith

lemma msum_nonneg {α : Type} (s : Multiset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith [hf a]

lemma le_msum {α : Type} (s : Multiset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (i : α)
    (hi : i ∈ s) : f i ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hi
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rcases Multiset.mem_cons.1 hi with h | h
    · rw [h]
      linarith [msum_nonneg s f hf]
    · linarith [ih h, hf a]

lemma width_pos (w : World)
    (h : Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0)) :
    0 < width w w.proton := by
  by_contra hW
  push_neg at hW
  have hev : ∀ᶠ t in Filter.atTop, (1 : ℝ) ≤ survival w w.proton t := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    unfold survival
    have h0 : 0 ≤ -(width w w.proton * t) := by nlinarith
    linarith [Real.add_one_le_exp (-(width w w.proton * t))]
  have := ge_of_tendsto h hev
  linarith

lemma pos_charge_product (w : World) (a : Fin w.n) (F : Multiset (Fin w.n))
    (h : 0 < w.rate a F) (hc : 0 < w.charge a) :
    ∃ j ∈ F, 0 < w.charge j ∧ w.mass j < w.mass a := by
  have hex : ∃ j ∈ F, 0 < w.charge j := by
    by_contra hn
    push_neg at hn
    have hs := msum_nonpos F w.charge hn
    rw [w.charge_cons a F h] at hs
    omega
  obtain ⟨j, hj, hjc⟩ := hex
  refine ⟨j, hj, hjc, ?_⟩
  have h1 := le_msum F w.mass w.mass_nonneg j hj
  have h2 := w.kinematic a F h
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨hs, -⟩
  have hW := width_pos w hs
  obtain ⟨F, hF⟩ : ∃ F, 0 < w.rate w.proton F := by
    by_contra hne
    push_neg at hne
    unfold width at hW
    have : ∑ F ∈ w.channels, w.rate w.proton F ≤ 0 :=
      Finset.sum_nonpos (fun F _ => hne F)
    linarith
  have hpc : 0 < w.charge w.proton := by rw [w.proton_charge]; norm_num
  obtain ⟨j, -, hjc, hjm⟩ := pos_charge_product w _ F hF hpc
  obtain ⟨x, hxS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun y => 0 < w.charge y ∧ w.mass y < w.mass w.proton)) w.mass
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjc, hjm⟩⟩
  have hx : 0 < w.charge x ∧ w.mass x < w.mass w.proton := (Finset.mem_filter.1 hxS).2
  have hzero : ∀ G, w.rate x G = 0 := by
    intro G
    rcases (w.rate_nonneg x G).lt_or_eq with h | h
    · exfalso
      obtain ⟨k, -, hkc, hkm⟩ := pos_charge_product w x G h hx.1
      have hk := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hkc, by linarith [hx.2]⟩)
      linarith
    · exact h.symm
  have hw : width w x = 0 := by
    unfold width
    exact Finset.sum_eq_zero (fun G _ => hzero G)
  refine ⟨x, hx.1, hx.2, fun t => ?_⟩
  simp [survival, hw]

def lone : World where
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
  refine ⟨lone, ?_⟩
  rintro ⟨x, -, hm, -⟩
  have h : (938.272 : ℝ) < 938.272 := hm
  linarith
