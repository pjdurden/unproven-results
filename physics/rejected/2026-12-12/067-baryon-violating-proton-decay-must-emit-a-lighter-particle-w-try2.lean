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
/-- Some open proton decay channel contains a product, distinct from and lighter than the
proton, whose electric charge differs from its baryon number. -/
def Result (w : World) : Prop :=
  ∃ F ∈ w.channels, 0 < w.rate w.proton F ∧
    ∃ b ∈ F, b ≠ w.proton ∧ w.mass b < w.mass w.proton ∧ ((w.charge b : ℚ) ≠ w.baryon b)

-- @@ Proof
lemma cast_sum {n : ℕ} (F : Multiset (Fin n)) (f : Fin n → ℤ) :
    (F.map (fun b => (f b : ℚ))).sum = (((F.map f).sum : ℤ) : ℚ) := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, ih]

lemma le_sum_of_mem {n : ℕ} (m : Fin n → ℝ) (hm : ∀ a, 0 ≤ m a) (F : Multiset (Fin n))
    (b : Fin n) (hb : b ∈ F) : m b ≤ (F.map m).sum := by
  induction F using Multiset.induction_on with
  | empty => simp at hb
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    rcases Multiset.mem_cons.1 hb with rfl | hs
    · have : 0 ≤ (s.map m).sum := Multiset.sum_nonneg (fun x hx => by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        exact hm y)
      linarith
    · have := ih hs
      linarith [hm a]

lemma mem_lighter (w : World) (a : Fin w.n) (F : Multiset (Fin w.n)) (h : 0 < w.rate a F)
    (b : Fin w.n) (hb : b ∈ F) : w.mass b < w.mass a :=
  lt_of_le_of_lt (le_sum_of_mem w.mass w.mass_nonneg F b hb) (w.kinematic a F h)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, F, hFc, hr, hB⟩
  refine ⟨F, hFc, hr, ?_⟩
  by_contra hcon
  push_neg at hcon
  have heq : F.map w.baryon = F.map (fun b => (w.charge b : ℚ)) := by
    apply Multiset.map_congr rfl
    intro b hb
    have hl := mem_lighter w w.proton F hr b hb
    have hne : b ≠ w.proton := fun h => by
      rw [h] at hl
      exact lt_irrefl _ hl
    exact (hcon b hb hne hl).symm
  apply hB
  rw [heq, cast_sum, w.charge_cons _ _ hr, w.proton_charge, w.proton_baryon] <;> norm_num

def bMass : Fin 3 → ℝ := ![938.272, 1, 1]
def bCharge : Fin 3 → ℤ := ![1, 1, 0]
def bBaryon : Fin 3 → ℚ := ![1, 1, 0]

def bRate (a : Fin 3) (F : Multiset (Fin 3)) : ℝ :=
  if a = 0 ∧ F = exChan then 1 else 0

def bWorld : World where
  n := 3
  mass := bMass
  charge := bCharge
  baryon := bBaryon
  proton := 0
  proton_mass := by simp [bMass]
  proton_charge := by simp [bCharge]
  proton_baryon := by simp [bBaryon]
  mass_nonneg := by
    intro a
    fin_cases a <;> norm_num [bMass]
  channels := {exChan}
  rate := bRate
  rate_nonneg := by
    intro a F
    unfold bRate
    split_ifs <;> norm_num
  rate_supp := by
    intro a F hF
    unfold bRate
    rw [if_neg]
    rintro ⟨_, rfl⟩
    exact hF (Finset.mem_singleton_self _)
  two_body := by
    intro a F h
    unfold bRate at h
    split_ifs at h with hc
    · rw [hc.2]
      simp [exChan]
    · exact absurd h (lt_irrefl _)
  charge_cons := by
    intro a F h
    unfold bRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [exChan, bCharge]
    · exact absurd h (lt_irrefl _)
  kinematic := by
    intro a F h
    unfold bRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      norm_num [exChan, bMass]
    · exact absurd h (lt_irrefl _)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨bWorld, ?_⟩
  rintro ⟨F, -, -, b, -, -, hm, hq⟩
  have key : ∀ c : Fin 3, bMass c < bMass 0 → (bCharge c : ℚ) = bBaryon c := by
    intro c
    fin_cases c <;> norm_num [bMass, bCharge, bBaryon]
  exact hq (key b hm)
