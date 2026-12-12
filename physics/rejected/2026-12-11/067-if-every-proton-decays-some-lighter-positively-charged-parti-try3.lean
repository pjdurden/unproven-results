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
/-- Some species lighter than the proton has positive electric charge and is absolutely
stable: its survival probability equals 1 at all times. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, w.mass a < 938.272 ∧ 0 < w.charge a ∧ ∀ t : ℝ, survival w a t = 1

-- @@ Proof
lemma msum_nonpos_int {ι : Type} (s : Multiset ι) (f : ι → ℤ) :
    (∀ x ∈ s, f x ≤ 0) → (s.map f).sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    linarith

lemma msum_nonneg_real {ι : Type} (s : Multiset ι) (f : ι → ℝ) :
    (∀ x ∈ s, 0 ≤ f x) → 0 ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    linarith

lemma le_msum_of_mem {ι : Type} (s : Multiset ι) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x)
    {b : ι} (hb : b ∈ s) : f b ≤ (s.map f).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.map_cons, Multiset.sum_cons]
  have := msum_nonneg_real t f (fun x _ => hf x)
  linarith

lemma width_nonneg' (w : World) (a : Fin w.n) : 0 ≤ width w a :=
  Finset.sum_nonneg (fun F _ => w.rate_nonneg a F)

lemma width_pos_of_decay (w : World)
    (h : Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0)) :
    0 < width w w.proton := by
  rcases (width_nonneg' w w.proton).lt_or_eq with hp | hz
  · exact hp
  · exfalso
    have hc : survival w w.proton = fun _ => (1 : ℝ) := by
      funext t
      simp [survival, ← hz]
    rw [hc] at h
    have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this

lemma open_channel (w : World) (hw : 0 < width w w.proton) :
    ∃ F ∈ w.channels, 0 < w.rate w.proton F := by
  by_contra hcon
  push_neg at hcon
  have : width w w.proton ≤ 0 := Finset.sum_nonpos hcon
  linarith

lemma lighter_pos (w : World) (a : Fin w.n) (F : Multiset (Fin w.n))
    (h : 0 < w.rate a F) (ha : 0 < w.charge a) :
    ∃ c, 0 < w.charge c ∧ w.mass c < w.mass a := by
  have hq := w.charge_cons a F h
  obtain ⟨c, hc, hcq⟩ : ∃ c ∈ F, 0 < w.charge c := by
    by_contra hcon
    push_neg at hcon
    have := msum_nonpos_int F w.charge hcon
    linarith
  refine ⟨c, hcq, ?_⟩
  have h1 := le_msum_of_mem F w.mass w.mass_nonneg hc
  have h2 := w.kinematic a F h
  linarith

lemma lightest_charged_stable (w : World) (a : Fin w.n) (ha : 0 < w.charge a)
    (hmin : ∀ c, 0 < w.charge c → w.mass a ≤ w.mass c) : width w a = 0 := by
  unfold width
  apply Finset.sum_eq_zero
  intro F _
  rcases (w.rate_nonneg a F).lt_or_eq with h | h
  · obtain ⟨c, hc, hm⟩ := lighter_pos w a F h ha
    have := hmin c hc
    linarith
  · exact h.symm

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨hdec, _⟩ := hH
  obtain ⟨F, _, hF⟩ := open_channel w (width_pos_of_decay w hdec)
  obtain ⟨b, hb, hbm⟩ :=
    lighter_pos w w.proton F hF (by rw [w.proton_charge]; norm_num)
  have hne : (Finset.univ.filter (fun x => 0 < w.charge x)).Nonempty :=
    ⟨b, by simp [hb]⟩
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image _ w.mass hne
  have ha : 0 < w.charge a := (Finset.mem_filter.mp haS).2
  have hmin' : ∀ c, 0 < w.charge c → w.mass a ≤ w.mass c :=
    fun c hc => hmin c (by simp [hc])
  refine ⟨a, ?_, ha, ?_⟩
  · have := hmin' b hb
    rw [w.proton_mass] at hbm
    linarith
  · intro t
    simp [survival, lightest_charged_stable w a ha hmin']

def loneWorld : World where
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
  refine ⟨loneWorld, ?_⟩
  rintro ⟨a, ha, _, _⟩
  exact lt_irrefl (938.272 : ℝ) ha
