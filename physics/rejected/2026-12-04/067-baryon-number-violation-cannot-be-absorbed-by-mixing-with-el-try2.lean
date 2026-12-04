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
/-- An additive quantum number `Q` is conserved by every decay that actually occurs. -/
def Conserved (w : World) (Q : Fin w.n → ℚ) : Prop :=
  ∀ a F, 0 < w.rate a F → (F.map Q).sum = Q a

/-- No conserved additive quantum number equals baryon number plus a multiple of electric
charge on the proton and on all species no heavier than the proton. -/
def Result (w : World) : Prop :=
  ∀ c : ℚ, ¬ ∃ Q : Fin w.n → ℚ, Conserved w Q ∧
    ∀ a, w.mass a ≤ w.mass w.proton → Q a = w.baryon a + c * (w.charge a : ℚ)

-- @@ Proof
lemma sum_lin {n : ℕ} (b : Fin n → ℚ) (ch : Fin n → ℤ) (c : ℚ) (F : Multiset (Fin n)) :
    (F.map (fun x => b x + c * (ch x : ℚ))).sum
      = (F.map b).sum + c * (((F.map ch).sum : ℤ) : ℚ) := by
  refine Multiset.induction_on F ?_ ?_
  · simp
  · intro a s ih
    simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, ih]
    ring

lemma le_sum_of_nonneg {n : ℕ} (m : Fin n → ℝ) (hm : ∀ a, 0 ≤ m a) (F : Multiset (Fin n)) :
    ∀ x ∈ F, m x ≤ (F.map m).sum := by
  refine Multiset.induction_on F ?_ ?_
  · intro x hx
    simp at hx
  · intro a s ih x hx
    rw [Multiset.map_cons, Multiset.sum_cons]
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · have : 0 ≤ (s.map m).sum := Multiset.sum_nonneg (fun y hy => by
          obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy
          exact hm z)
      linarith
    · have := ih x hx
      linarith [hm a]

lemma mem_light (w : World) {a : Fin w.n} {F : Multiset (Fin w.n)} (h : 0 < w.rate a F)
    {x : Fin w.n} (hx : x ∈ F) : w.mass x ≤ w.mass a := by
  have h1 := le_sum_of_nonneg w.mass w.mass_nonneg F x hx
  exact le_of_lt (lt_of_le_of_lt h1 (w.kinematic a F h))

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, F, _, hpos, hviol⟩ c ⟨Q, hcons, hagree⟩
  have hQ : (F.map Q).sum = Q w.proton := hcons _ _ hpos
  have hmap : F.map Q = F.map (fun x => w.baryon x + c * (w.charge x : ℚ)) := by
    apply Multiset.map_congr rfl
    intro x hx
    exact hagree x (mem_light w hpos hx)
  rw [hmap, sum_lin, w.charge_cons _ _ hpos, hagree w.proton le_rfl, w.proton_charge,
    w.proton_baryon] at hQ
  apply hviol
  rw [w.proton_baryon]
  push_cast at hQ
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨exWorld 0 le_rfl, ?_⟩
  intro h
  apply h 0
  refine ⟨(exWorld 0 le_rfl).baryon, ?_, ?_⟩
  · intro a F hF
    simp [exWorld, exRate] at hF
  · intro a _
    simp
