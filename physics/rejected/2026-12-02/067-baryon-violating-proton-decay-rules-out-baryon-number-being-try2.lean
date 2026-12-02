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
/-- Among species no heavier than the proton, baryon number is not a fixed rational
multiple of electric charge. -/
def Result (w : World) : Prop :=
  ¬ ∃ q : ℚ, ∀ b : Fin w.n, w.mass b ≤ 938.272 → w.baryon b = q * (w.charge b : ℚ)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨_, F, _, hpos, hne⟩ ⟨q, hq⟩
  have hp := hq w.proton (le_of_eq w.proton_mass)
  rw [w.proton_baryon, w.proton_charge] at hp
  push_cast at hp
  have hq1 : q = 1 := by linarith
  have hkin := w.kinematic _ _ hpos
  rw [w.proton_mass] at hkin
  have hlight : ∀ x ∈ F, w.mass x ≤ 938.272 := by
    intro x hx
    have h1 : w.mass x ≤ (F.map w.mass).sum :=
      Multiset.single_le_sum (fun y hy => by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
        exact w.mass_nonneg z) _ (Multiset.mem_map_of_mem _ hx)
    linarith
  have hmap : F.map w.baryon = F.map (fun b => q * (w.charge b : ℚ)) :=
    Multiset.map_congr rfl (fun x hx => hq x (hlight x hx))
  have hcast : ∀ G : Multiset (Fin w.n),
      (G.map (fun b => (w.charge b : ℚ))).sum = (((G.map w.charge).sum : ℤ) : ℚ) := by
    intro G
    refine Multiset.induction_on G ?_ ?_
    · rw [Multiset.map_zero, Multiset.map_zero, Multiset.sum_zero, Multiset.sum_zero,
        Int.cast_zero]
    · intro a s ih
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih,
        Int.cast_add]
  have key : (F.map w.baryon).sum = q * (((F.map w.charge).sum : ℤ) : ℚ) := by
    rw [hmap, Multiset.sum_map_mul_left, hcast F]
  rw [w.charge_cons _ _ hpos, w.proton_charge, hq1] at key
  rw [w.proton_baryon] at hne
  apply hne
  rw [key]
  norm_num

/-- A world containing only a stable proton. -/
def soloWorld : World where
  n := 1
  mass := fun _ => 938.272
  charge := fun _ => 1
  baryon := fun _ => 1
  proton := 0
  proton_mass := rfl
  proton_charge := rfl
  proton_baryon := rfl
  mass_nonneg := by intro _; norm_num
  channels := ∅
  rate := fun _ _ => 0
  rate_nonneg := fun _ _ => le_rfl
  rate_supp := fun _ _ _ => rfl
  two_body := fun _ _ h => absurd h (lt_irrefl _)
  charge_cons := fun _ _ h => absurd h (lt_irrefl _)
  kinematic := fun _ _ h => absurd h (lt_irrefl _)

theorem needs : ∃ w, ¬ Result w :=
  ⟨soloWorld, fun h => h ⟨1, fun b _ => by
    show (1 : ℚ) = 1 * ((1 : ℤ) : ℚ)
    norm_num⟩⟩
