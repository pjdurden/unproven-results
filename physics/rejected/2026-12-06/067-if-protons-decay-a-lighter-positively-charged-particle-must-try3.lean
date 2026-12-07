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
/-- Some species lighter than the proton has positive electric charge and never decays:
its survival probability is 1 at all times. -/
def Result (w : World) : Prop :=
  ∃ s : Fin w.n, w.mass s < w.mass w.proton ∧ 0 < w.charge s ∧ ∀ t : ℝ, survival w s t = 1

-- @@ Proof
lemma msum_nonpos_int (s : Multiset ℤ) (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun x hx => h x (Multiset.mem_cons.mpr (Or.inr hx)))
    linarith

lemma msum_nonneg_real (s : Multiset ℝ) (h : ∀ x ∈ s, 0 ≤ x) : 0 ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun x hx => h x (Multiset.mem_cons.mpr (Or.inr hx)))
    linarith

lemma le_msum_real (s : Multiset ℝ) (h : ∀ x ∈ s, 0 ≤ x) (y : ℝ) (hy : y ∈ s) :
    y ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hy
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have hs : ∀ x ∈ s, 0 ≤ x := fun x hx => h x (Multiset.mem_cons.mpr (Or.inr hx))
    have hsum := msum_nonneg_real s hs
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · linarith
    · have := ih hs hy'
      have ha := h a (Multiset.mem_cons.mpr (Or.inl rfl))
      linarith

lemma pos_lighter_product (w : World) (a : Fin w.n) (F : Multiset (Fin w.n))
    (hr : 0 < w.rate a F) (ha : 0 < w.charge a) :
    ∃ b ∈ F, 0 < w.charge b ∧ w.mass b < w.mass a := by
  have hc := w.charge_cons a F hr
  have hk := w.kinematic a F hr
  have hex : ∃ b ∈ F, 0 < w.charge b := by
    by_contra h
    push_neg at h
    have hle : (F.map w.charge).sum ≤ 0 := by
      apply msum_nonpos_int
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
      exact h b hb
    linarith
  obtain ⟨b, hb, hpos⟩ := hex
  refine ⟨b, hb, hpos, ?_⟩
  have hle : w.mass b ≤ (F.map w.mass).sum := by
    apply le_msum_real
    · intro x hx
      obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hx
      exact w.mass_nonneg c
    · exact Multiset.mem_map_of_mem _ hb
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, F, _, hF, _⟩
  classical
  have hp : 0 < w.charge w.proton := by rw [w.proton_charge]; norm_num
  obtain ⟨b, _, hb, hbm⟩ := pos_lighter_product w w.proton F hF hp
  let S : Finset (Fin w.n) :=
    Finset.univ.filter (fun s : Fin w.n => 0 < w.charge s ∧ w.mass s < w.mass w.proton)
  have hne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hbm⟩⟩
  obtain ⟨s, hsS, hmin⟩ := S.exists_min_image w.mass hne
  have hs : 0 < w.charge s ∧ w.mass s < w.mass w.proton := (Finset.mem_filter.mp hsS).2
  have hzero : ∀ G, w.rate s G = 0 := by
    intro G
    by_contra hne0
    have hpos : 0 < w.rate s G := lt_of_le_of_ne (w.rate_nonneg s G) (Ne.symm hne0)
    obtain ⟨c, _, hc, hcm⟩ := pos_lighter_product w s G hpos hs.1
    have hcS : c ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, by linarith [hs.2]⟩
    have := hmin c hcS
    linarith
  refine ⟨s, hs.2, hs.1, fun t => ?_⟩
  simp [survival, width, hzero]

def soloWorld : World where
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
  two_body := fun _ _ h => absurd h (lt_irrefl 0)
  charge_cons := fun _ _ h => absurd h (lt_irrefl 0)
  kinematic := fun _ _ h => absurd h (lt_irrefl 0)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨soloWorld, ?_⟩
  rintro ⟨s, hs, _⟩
  exact absurd hs (lt_irrefl _)
