-- @@ Hyp
/-- Neutron mass in MeV. -/
def neutronMass : ℝ := 939565 / 1000

/-- Particle species with their quantum numbers, together with the decay rates of the
free neutron into every final state (a finite multiset of species).
Whether any dark final state has nonzero rate is left entirely open. -/
structure World : Type where
  /-- number of particle species -/
  n : ℕ
  /-- masses in MeV -/
  mass : Fin n → ℝ
  /-- electric charge in units of the proton charge -/
  charge : Fin n → ℤ
  /-- twice the spin -/
  twoSpin : Fin n → ℕ
  /-- baryon number -/
  baryon : Fin n → ℤ
  /-- species outside the Standard Model, belonging to a dark sector -/
  dark : Fin n → Prop
  proton : Fin n
  electron : Fin n
  antineutrino : Fin n
  mass_nonneg : ∀ i, 0 ≤ mass i
  proton_mass : mass proton = 938272 / 1000
  electron_mass : mass electron = 511 / 1000
  antineutrino_mass : mass antineutrino < 1 / 1000000
  proton_visible : ¬ dark proton
  electron_visible : ¬ dark electron
  antineutrino_visible : ¬ dark antineutrino
  proton_charge : charge proton = 1
  electron_charge : charge electron = -1
  antineutrino_charge : charge antineutrino = 0
  proton_spin : twoSpin proton = 1
  electron_spin : twoSpin electron = 1
  antineutrino_spin : twoSpin antineutrino = 1
  proton_baryon : baryon proton = 1
  electron_baryon : baryon electron = 0
  antineutrino_baryon : baryon antineutrino = 0
  /-- dark particles are electrically neutral -/
  dark_neutral : ∀ i, dark i → charge i = 0
  /-- the proton is the only visible baryon lighter than the neutron -/
  light_baryon : ∀ i, ¬ dark i → 0 < baryon i → mass i < neutronMass → i = proton
  /-- decay rate (per second) of a free neutron into each final state -/
  rate : Multiset (Fin n) → ℝ
  rate_nonneg : ∀ s, 0 ≤ rate s
  rate_summable : Summable rate
  /-- ordinary beta decay occurs -/
  beta_pos : 0 < rate {proton, electron, antineutrino}
  /-- energy conservation -/
  energy_cons : ∀ s, 0 < rate s → (s.map mass).sum < neutronMass
  /-- charge conservation -/
  charge_cons : ∀ s, 0 < rate s → (s.map charge).sum = 0
  /-- the neutron is a fermion, so the final state has half-odd-integer spin -/
  spin_cons : ∀ s, 0 < rate s → Odd (s.map twoSpin).sum
  /-- baryon number conservation in purely visible decays -/
  baryon_cons : ∀ s, 0 < rate s → (∀ i ∈ s, ¬ dark i) → (s.map baryon).sum = 1

/-- A dark decay: some product is a dark particle and no proton is emitted. -/
def World.DarkDecay (w : World) (s : Multiset (Fin w.n)) : Prop :=
  (∃ i ∈ s, w.dark i) ∧ w.proton ∉ s

/-- Total decay rate of the free neutron. -/
def World.totalRate (w : World) : ℝ := ∑' s, w.rate s

/-- Total rate of dark decays. -/
def World.darkRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | w.DarkDecay s} w.rate s

/-- Total rate of decays with a proton in the final state. -/
def World.protonRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | w.proton ∈ s} w.rate s

/-- Fraction of neutron decays that are dark. -/
def World.darkBranching (w : World) : ℝ := w.darkRate / w.totalRate

/-- The bottle method counts surviving neutrons. -/
def World.bottleLifetime (w : World) : ℝ := 1 / w.totalRate

/-- The beam method counts emitted protons. -/
def World.beamLifetime (w : World) : ℝ := 1 / w.protonRate

/-- About one percent of neutron decays go to dark particles: the dark branching
fraction equals one percent when rounded to the nearest percent. -/
def Hypothesis (w : World) : Prop :=
  1 / 200 ≤ w.darkBranching ∧ w.darkBranching < 3 / 200

/-! Sample worlds: species 0 = proton, 1 = electron, 2 = antineutrino,
3 = dark fermion, 4 = photon. -/

def sm : Fin 5 → ℝ := ![938272 / 1000, 511 / 1000, 0, 938, 0]
def sc : Fin 5 → ℤ := ![1, -1, 0, 0, 0]
def sj : Fin 5 → ℕ := ![1, 1, 1, 1, 2]
def sb : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
def betaCh : Multiset (Fin 5) := {0, 1, 2}
def darkCh : Multiset (Fin 5) := {3, 4}

def sR (b : ℝ) (s : Multiset (Fin 5)) : ℝ :=
  (if s = betaCh then 1 - b else 0) + (if s = darkCh then b else 0)

theorem three_mem_dark : (3 : Fin 5) ∈ darkCh := by
  first | decide | simp [darkCh]

theorem zero_notMem_dark : (0 : Fin 5) ∉ darkCh := by
  first | decide | simp [darkCh]

theorem zero_mem_beta : (0 : Fin 5) ∈ betaCh := by
  first | decide | simp [betaCh]

theorem dark_ne_beta : darkCh ≠ betaCh := by
  intro h
  have h0 := zero_mem_beta
  rw [← h] at h0
  exact zero_notMem_dark h0

theorem sR_supp {b : ℝ} {s : Multiset (Fin 5)} (h : 0 < sR b s) :
    s = betaCh ∨ s = darkCh := by
  by_contra hn
  have h1 : s ≠ betaCh := fun e => hn (Or.inl e)
  have h2 : s ≠ darkCh := fun e => hn (Or.inr e)
  unfold sR at h
  rw [if_neg h1, if_neg h2] at h
  norm_num at h

theorem sR_nonneg {b : ℝ} (h0 : 0 ≤ b) (h1 : b < 1) (s : Multiset (Fin 5)) :
    0 ≤ sR b s := by
  unfold sR
  apply add_nonneg
  · split_ifs
    · linarith
    · exact le_refl _
  · split_ifs
    · exact h0
    · exact le_refl _

theorem sR_beta {b : ℝ} (h1 : b < 1) : 0 < sR b betaCh := by
  unfold sR
  rw [if_pos rfl, if_neg dark_ne_beta.symm]
  linarith

theorem sR_hasSum (b : ℝ) : HasSum (sR b) 1 := by
  have h1 : HasSum (fun s : Multiset (Fin 5) => if s = betaCh then (1 - b) else 0) (1 - b) :=
    hasSum_ite_eq betaCh (1 - b)
  have h2 : HasSum (fun s : Multiset (Fin 5) => if s = darkCh then b else 0) b :=
    hasSum_ite_eq darkCh b
  have h := h1.add h2
  have e : (1 - b) + b = 1 := by ring
  rw [e] at h
  exact h

theorem sm_nonneg : ∀ i : Fin 5, 0 ≤ sm i := by
  intro i
  fin_cases i
  · show (0 : ℝ) ≤ 938272 / 1000
    norm_num
  · show (0 : ℝ) ≤ 511 / 1000
    norm_num
  · show (0 : ℝ) ≤ 0
    norm_num
  · show (0 : ℝ) ≤ 938
    norm_num
  · show (0 : ℝ) ≤ 0
    norm_num

theorem mass_beta : (betaCh.map sm).sum < neutronMass := by
  show (Multiset.map sm (Multiset.cons 0 (Multiset.cons 1 {2}))).sum < _
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_singleton]
  show (938272 / 1000 : ℝ) + (511 / 1000 + 0) < 939565 / 1000
  norm_num

theorem mass_dark : (darkCh.map sm).sum < neutronMass := by
  show (Multiset.map sm (Multiset.cons 3 {4})).sum < _
  rw [Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  show (938 : ℝ) + 0 < 939565 / 1000
  norm_num

theorem charge_beta : (betaCh.map sc).sum = 0 := by
  first | decide | rfl | simp [betaCh, sc]

theorem charge_dark : (darkCh.map sc).sum = 0 := by
  first | decide | rfl | simp [darkCh, sc]

theorem spin_beta : Odd (betaCh.map sj).sum := by
  have e : (betaCh.map sj).sum = 3 := by
    first | decide | rfl | simp [betaCh, sj]
  rw [e]
  exact ⟨1, by norm_num⟩

theorem spin_dark : Odd (darkCh.map sj).sum := by
  have e : (darkCh.map sj).sum = 3 := by
    first | decide | rfl | simp [darkCh, sj]
  rw [e]
  exact ⟨1, by norm_num⟩

theorem baryon_beta : (betaCh.map sb).sum = 1 := by
  first | decide | rfl | simp [betaCh, sb]

theorem sc_dark : ∀ i : Fin 5, i = 3 → sc i = 0 := by
  intro i h
  rw [h]
  rfl

theorem sb_pos : ∀ i : Fin 5, 0 < sb i → i = 0 := by
  decide

def sample (b : ℝ) (h0 : 0 ≤ b) (h1 : b < 1) : World where
  n := 5
  mass := sm
  charge := sc
  twoSpin := sj
  baryon := sb
  dark := fun i => i = 3
  proton := 0
  electron := 1
  antineutrino := 2
  mass_nonneg := sm_nonneg
  proton_mass := rfl
  electron_mass := rfl
  antineutrino_mass := by
    show (0 : ℝ) < 1 / 1000000
    norm_num
  proton_visible := by
    show ¬ ((0 : Fin 5) = 3)
    decide
  electron_visible := by
    show ¬ ((1 : Fin 5) = 3)
    decide
  antineutrino_visible := by
    show ¬ ((2 : Fin 5) = 3)
    decide
  proton_charge := rfl
  electron_charge := rfl
  antineutrino_charge := rfl
  proton_spin := rfl
  electron_spin := rfl
  antineutrino_spin := rfl
  proton_baryon := rfl
  electron_baryon := rfl
  antineutrino_baryon := rfl
  dark_neutral := sc_dark
  light_baryon := fun i _ hb _ => sb_pos i hb
  rate := sR b
  rate_nonneg := sR_nonneg h0 h1
  rate_summable := (sR_hasSum b).summable
  beta_pos := sR_beta h1
  energy_cons := by
    intro s hs
    rcases sR_supp hs with h | h
    · rw [h]
      exact mass_beta
    · rw [h]
      exact mass_dark
  charge_cons := by
    intro s hs
    rcases sR_supp hs with h | h
    · rw [h]
      exact charge_beta
    · rw [h]
      exact charge_dark
  spin_cons := by
    intro s hs
    rcases sR_supp hs with h | h
    · rw [h]
      exact spin_beta
    · rw [h]
      exact spin_dark
  baryon_cons := by
    intro s hs hv
    rcases sR_supp hs with h | h
    · rw [h]
      exact baryon_beta
    · exfalso
      rw [h] at hv
      exact hv 3 three_mem_dark rfl

theorem indicator_dark (b : ℝ) :
    Set.indicator {s : Multiset (Fin 5) | (∃ i ∈ s, i = 3) ∧ (0 : Fin 5) ∉ s} (sR b)
      = fun s => if s = darkCh then b else 0 := by
  funext s
  by_cases h2 : s = darkCh
  · have hm : s ∈ {s : Multiset (Fin 5) | (∃ i ∈ s, i = 3) ∧ (0 : Fin 5) ∉ s} := by
      rw [h2]
      exact ⟨⟨3, three_mem_dark, rfl⟩, zero_notMem_dark⟩
    have hn : s ≠ betaCh := by
      rw [h2]
      exact dark_ne_beta
    rw [Set.indicator_of_mem hm]
    show sR b s = if s = darkCh then b else 0
    unfold sR
    rw [if_neg hn, zero_add]
  · show _ = if s = darkCh then b else 0
    rw [if_neg h2]
    apply Set.indicator_apply_eq_zero.2
    intro hd
    obtain ⟨_, hp⟩ := hd
    have hn : s ≠ betaCh := by
      intro e
      apply hp
      rw [e]
      exact zero_mem_beta
    unfold sR
    rw [if_neg hn, if_neg h2, add_zero]

theorem sample_branching (b : ℝ) (h0 : 0 ≤ b) (h1 : b < 1) :
    (sample b h0 h1).darkBranching = b := by
  have hd : (sample b h0 h1).darkRate = b := by
    show (∑' s : Multiset (Fin 5),
      Set.indicator {s : Multiset (Fin 5) | (∃ i ∈ s, i = 3) ∧ (0 : Fin 5) ∉ s} (sR b) s) = b
    rw [indicator_dark]
    have h2 : HasSum (fun s : Multiset (Fin 5) => if s = darkCh then b else 0) b :=
      hasSum_ite_eq darkCh b
    exact h2.tsum_eq
  have ht : (sample b h0 h1).totalRate = 1 := by
    show (∑' s : Multiset (Fin 5), sR b s) = 1
    exact (sR_hasSum b).tsum_eq
  unfold World.darkBranching
  rw [hd, ht, div_one]

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨sample (1 / 100) (by norm_num) (by norm_num), ?_⟩
  unfold Hypothesis
  rw [sample_branching]
  constructor <;> norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨sample 0 (by norm_num) (by norm_num), ?_⟩
  unfold Hypothesis
  rw [sample_branching]
  rintro ⟨h, _⟩
  norm_num at h

-- @@ Stmt
/-- Relativistic energy at the Fermi surface. -/
def fermiEnergy (m k : ℝ) : ℝ := Real.sqrt (m ^ 2 + k ^ 2)

/-- Chemical potential of degenerate neutrons with Fermi momentum `kn`. -/
def neutronMu (kn : ℝ) : ℝ := fermiEnergy neutronMass kn

/-- Number density of a Fermi sea with spin degeneracy `g` and Fermi momentum `k`. -/
def seaDensity (g k : ℝ) : ℝ := g * k ^ 3 / (6 * Real.pi ^ 2)

/-- Cold ideal neutron matter in equilibrium with all open neutron decay channels.
`mu i` is the chemical potential of species `i`, and `k i` its Fermi momentum, which is
zero when the species has no Fermi sea (in particular for bosons). -/
structure World.ColdEquilibrium (w : World) (kn mue : ℝ) (mu k : Fin w.n → ℝ) : Prop where
  kn_pos : 0 < kn
  k_nonneg : ∀ i, 0 ≤ k i
  sea : ∀ i, 0 < k i → Odd (w.twoSpin i) ∧ mu i = fermiEnergy (w.mass i) (k i)
  empty : ∀ i, k i = 0 → mu i ≤ w.mass i
  visible : ∀ i, ¬ w.dark i →
    mu i = (w.baryon i : ℝ) * neutronMu kn - (w.charge i : ℝ) * mue
  balance : ∀ s, 0 < w.rate s → (s.map mu).sum = neutronMu kn

/-- Kinetic Fermi energy of a species if it is a dark fermion, and zero otherwise. -/
def World.darkSea (w : World) (k : Fin w.n → ℝ) : Fin w.n → ℝ :=
  Set.indicator {i | w.dark i ∧ Odd (w.twoSpin i)}
    (fun i => fermiEnergy (w.mass i) (k i) - w.mass i)

/-- Every equilibrium has an open proton-free dark channel whose dark fermions have total
Fermi kinetic energy above the neutron's, one of them with a filled sea; if it is the only
dark product, it is more abundant than the neutrons. -/
def Result (w : World) : Prop :=
  ∀ (kn mue : ℝ) (mu k : Fin w.n → ℝ), w.ColdEquilibrium kn mue mu k →
    ∃ s, 0 < w.rate s ∧ w.DarkDecay s ∧
      neutronMu kn - neutronMass < (s.map (w.darkSea k)).sum ∧
      ∃ i, i ∈ s ∧ w.dark i ∧ Odd (w.twoSpin i) ∧ 0 < k i ∧
        ∀ t : Multiset (Fin w.n), s = i ::ₘ t → (∀ j ∈ t, ¬ w.dark j) →
          kn < k i ∧
          seaDensity 2 kn < seaDensity ((w.twoSpin i : ℝ) + 1) (k i)

-- @@ Proof
theorem ms_le {α : Type} (s : Multiset α) (f g : α → ℝ) :
    (∀ i ∈ s, f i ≤ g i) → (s.map f).sum ≤ (s.map g).sum := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ih h
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a t))
      (ih (fun i hi => h i (Multiset.mem_cons_of_mem hi)))

theorem ms_nonneg {α : Type} (s : Multiset α) (f : α → ℝ) (h : ∀ i, 0 ≤ f i) :
    0 ≤ (s.map f).sum := by
  have h1 := ms_le s (fun _ => (0 : ℝ)) f (fun i _ => h i)
  have hz : (s.map (fun _ : α => (0 : ℝ))).sum = 0 := by simp
  linarith

theorem ms_split {α : Type} (s : Multiset α) (a b : α → ℝ) (c : α → ℤ) (e : ℝ) :
    (s.map (fun i => a i + b i - (c i : ℝ) * e)).sum
      = (s.map a).sum + (s.map b).sum - (((s.map c).sum : ℤ) : ℝ) * e := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro x t ih
    simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add]
    rw [ih]
    ring

theorem ms_neg {α : Type} (s : Multiset α) (c : α → ℤ) (e : ℝ) :
    (s.map (fun i => -((c i : ℝ) * e))).sum = -((((s.map c).sum : ℤ) : ℝ) * e) := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro x t ih
    simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add]
    rw [ih]
    ring

theorem le_fermi (m k : ℝ) : m ≤ fermiEnergy m k := by
  unfold fermiEnergy
  exact (le_abs_self m).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg k]))

theorem le_fermi' (m k : ℝ) : k ≤ fermiEnergy m k := by
  unfold fermiEnergy
  exact (le_abs_self k).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg m]))

theorem fermi_zero {m : ℝ} (hm : 0 ≤ m) : fermiEnergy m 0 = m := by
  unfold fermiEnergy
  have e : m ^ 2 + (0 : ℝ) ^ 2 = m ^ 2 := by ring
  rw [e, Real.sqrt_sq hm]

theorem fermi_nonneg (m k : ℝ) : 0 ≤ fermiEnergy m k := Real.sqrt_nonneg _

theorem fermi_sq (m k : ℝ) : fermiEnergy m k ^ 2 = m ^ 2 + k ^ 2 := by
  unfold fermiEnergy
  exact Real.sq_sqrt (by nlinarith [sq_nonneg m, sq_nonneg k])

theorem exists_dark (w : World) (hw : Hypothesis w) :
    ∃ s, 0 < w.rate s ∧ w.DarkDecay s := by
  by_contra h
  have h0 : ∀ s, Set.indicator {s | w.DarkDecay s} w.rate s = 0 := by
    intro s
    apply Set.indicator_apply_eq_zero.2
    intro hd
    by_contra hne
    exact h ⟨s, lt_of_le_of_ne (w.rate_nonneg s) (Ne.symm hne), hd⟩
  have hz : w.darkRate = 0 := by
    unfold World.darkRate
    calc (∑' s, Set.indicator {s | w.DarkDecay s} w.rate s)
        = ∑' _s : Multiset (Fin w.n), (0 : ℝ) := tsum_congr h0
      _ = 0 := tsum_zero
  have h1 := hw.1
  unfold World.darkBranching at h1
  rw [hz, zero_div] at h1
  norm_num at h1

theorem mass_lt (w : World) (s : Multiset (Fin w.n)) (hs : 0 < w.rate s)
    (i : Fin w.n) (hi : i ∈ s) : w.mass i < neutronMass := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hi
  have h := w.energy_cons s hs
  rw [ht, Multiset.map_cons, Multiset.sum_cons] at h
  have h2 := ms_nonneg t w.mass w.mass_nonneg
  linarith

theorem vis_baryon (w : World) (s : Multiset (Fin w.n)) (hs : 0 < w.rate s)
    (hp : w.proton ∉ s) (j : Fin w.n) (hj : j ∈ s) (hd : ¬ w.dark j) :
    w.baryon j ≤ 0 := by
  by_contra hb
  have hb' : 0 < w.baryon j := not_le.1 hb
  have e := w.light_baryon j hd hb' (mass_lt w s hs j hj)
  apply hp
  rw [← e]
  exact hj

theorem sea_nonneg (w : World) (k : Fin w.n → ℝ) (i : Fin w.n) :
    0 ≤ w.darkSea k i := by
  unfold World.darkSea
  apply Set.indicator_nonneg
  intro j _
  exact sub_nonneg.2 (le_fermi _ _)

theorem sea_mem (w : World) (k : Fin w.n → ℝ) (i : Fin w.n)
    (hi : w.dark i) (ho : Odd (w.twoSpin i)) :
    w.darkSea k i = fermiEnergy (w.mass i) (k i) - w.mass i := by
  have hm : i ∈ {i | w.dark i ∧ Odd (w.twoSpin i)} := ⟨hi, ho⟩
  unfold World.darkSea
  rw [Set.indicator_of_mem hm]

theorem density_lt {a b g : ℝ} (ha : 0 ≤ a) (hab : a < b) (hg : 2 ≤ g) :
    seaDensity 2 a < seaDensity g b := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have h3 : a ^ 3 < b ^ 3 := by
    have h1 : 0 < b - a := sub_pos.2 hab
    have h2 : 0 < b ^ 2 + a * b + a ^ 2 := by
      have := pow_pos hb 2
      have := mul_nonneg ha hb.le
      have := sq_nonneg a
      linarith
    have h4 := mul_pos h1 h2
    have e : (b - a) * (b ^ 2 + a * b + a ^ 2) = b ^ 3 - a ^ 3 := by ring
    rw [e] at h4
    linarith
  have hb3 : 0 < b ^ 3 := pow_pos hb 3
  have hmul := mul_nonneg (sub_nonneg.2 hg) hb3.le
  have hnum : 2 * a ^ 3 < g * b ^ 3 := by
    have e : (g - 2) * b ^ 3 = g * b ^ 3 - 2 * b ^ 3 := by ring
    rw [e] at hmul
    linarith
  have hc : 0 < 6 * Real.pi ^ 2 := mul_pos (by norm_num) (pow_pos Real.pi_pos 2)
  unfold seaDensity
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hnum (inv_pos.2 hc)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw kn mue mu k hE
  obtain ⟨s, hs, hd⟩ := exists_dark w hw
  have hmun : neutronMass ≤ neutronMu kn := le_fermi _ _
  have hpos : 0 ≤ neutronMu kn := fermi_nonneg _ _
  have hvmu : ∀ j ∈ s, ¬ w.dark j → mu j ≤ -((w.charge j : ℝ) * mue) := by
    intro j hj hjd
    rw [hE.visible j hjd]
    have hb : (w.baryon j : ℝ) ≤ 0 := by
      exact_mod_cast vis_baryon w s hs hd.2 j hj hjd
    have h1 : 0 ≤ (-(w.baryon j : ℝ)) * neutronMu kn :=
      mul_nonneg (neg_nonneg.2 hb) hpos
    have e : (-(w.baryon j : ℝ)) * neutronMu kn
        = -((w.baryon j : ℝ) * neutronMu kn) := by ring
    rw [e] at h1
    linarith
  have hpt : ∀ i ∈ s, mu i ≤
      (fun i => w.darkSea k i + w.mass i - (w.charge i : ℝ) * mue) i := by
    intro i hi
    show mu i ≤ w.darkSea k i + w.mass i - (w.charge i : ℝ) * mue
    have h2 := sea_nonneg w k i
    by_cases hid : w.dark i
    · have hq : (w.charge i : ℝ) = 0 := by
        exact_mod_cast w.dark_neutral i hid
      rw [hq]
      rcases lt_or_eq_of_le (hE.k_nonneg i) with hk | hk
      · obtain ⟨ho, hm⟩ := hE.sea i hk
        rw [sea_mem w k i hid ho, hm]
        linarith
      · have h1 := hE.empty i hk.symm
        linarith
    · have h1 := hvmu i hi hid
      have h3 := w.mass_nonneg i
      linarith
  have hen : neutronMu kn - neutronMass < (s.map (w.darkSea k)).sum := by
    have h1 := ms_le s mu _ hpt
    have h2 := ms_split s (w.darkSea k) w.mass w.charge mue
    have h3 := hE.balance s hs
    have h4 := w.energy_cons s hs
    have h5 := w.charge_cons s hs
    rw [h5] at h2
    have h6 : (((0 : ℤ) : ℝ)) * mue = 0 := by simp
    rw [h6] at h2
    have h7 : (s.map mu).sum ≤ (s.map (w.darkSea k)).sum + (s.map w.mass).sum - 0 :=
      h1.trans (le_of_eq h2)
    linarith
  have hex : ∃ i, i ∈ s ∧ w.dark i ∧ Odd (w.twoSpin i) ∧ 0 < k i := by
    by_contra hno
    have hz : ∀ i ∈ s, w.darkSea k i ≤ (fun _ : Fin w.n => (0 : ℝ)) i := by
      intro i hi
      show w.darkSea k i ≤ 0
      by_cases hm : w.dark i ∧ Odd (w.twoSpin i)
      · have hk : k i = 0 := by
          rcases lt_or_eq_of_le (hE.k_nonneg i) with hk | hk
          · exact absurd ⟨i, hi, hm.1, hm.2, hk⟩ hno
          · exact hk.symm
        rw [sea_mem w k i hm.1 hm.2, hk, fermi_zero (w.mass_nonneg i)]
        linarith
      · unfold World.darkSea
        apply le_of_eq
        apply Set.indicator_apply_eq_zero.2
        intro h
        exact absurd h hm
    have h1 := ms_le s (w.darkSea k) _ hz
    have h2 : (s.map (fun _ : Fin w.n => (0 : ℝ))).sum = 0 := by simp
    have h3 : (s.map (w.darkSea k)).sum ≤ 0 := h1.trans (le_of_eq h2)
    linarith
  obtain ⟨i, his, hid, hio, hik⟩ := hex
  refine ⟨s, hs, hd, hen, i, his, hid, hio, hik, ?_⟩
  intro t ht hv
  have hch := w.charge_cons s hs
  have hbal := hE.balance s hs
  have hts : ∀ j ∈ t, j ∈ s := by
    intro j hj
    rw [ht]
    exact Multiset.mem_cons_of_mem hj
  rw [ht, Multiset.map_cons, Multiset.sum_cons] at hch hbal
  rw [w.dark_neutral i hid, zero_add] at hch
  have hle := ms_le t mu (fun j => -((w.charge j : ℝ) * mue))
    (fun j hj => hvmu j (hts j hj) (hv j hj))
  have hsum := ms_neg t w.charge mue
  rw [hch] at hsum
  have hzero : -(((0 : ℤ) : ℝ) * mue) = 0 := by simp
  rw [hzero] at hsum
  have hle' : (t.map mu).sum ≤ 0 := hle.trans (le_of_eq hsum)
  have hmi : neutronMu kn ≤ fermiEnergy (w.mass i) (k i) := by
    have h1 := (hE.sea i hik).2
    linarith
  have hsq : neutronMu kn ^ 2 ≤ fermiEnergy (w.mass i) (k i) ^ 2 := by
    nlinarith [hmi, hpos]
  have e1 : neutronMu kn ^ 2 = neutronMass ^ 2 + kn ^ 2 := fermi_sq _ _
  rw [e1, fermi_sq] at hsq
  have hml := mass_lt w s hs i his
  have hm0 := w.mass_nonneg i
  have hmsq : w.mass i ^ 2 < neutronMass ^ 2 := by
    nlinarith [hml, hm0]
  have hkk : kn < k i := by
    by_contra hn
    have hn' : k i ≤ kn := not_lt.1 hn
    have : k i ^ 2 ≤ kn ^ 2 := by
      nlinarith [hn', hik]
    linarith
  refine ⟨hkk, density_lt hE.kn_pos.le hkk ?_⟩
  have h1 : 1 ≤ w.twoSpin i := by
    obtain ⟨m, hm⟩ := hio
    omega
  have h2 : (1 : ℝ) ≤ (w.twoSpin i : ℝ) := by exact_mod_cast h1
  linarith

/-! Explicit equilibria in the sample worlds. -/

def pE : ℝ := fermiEnergy (938272 / 1000) 1000
def eE : ℝ := fermiEnergy (511 / 1000) 1000
def sMu (x : ℝ) : Fin 5 → ℝ := ![pE, eE, 0, x, 0]
def sK (y : ℝ) : Fin 5 → ℝ := ![1000, 1000, 0, y, 0]
def sKn : ℝ := Real.sqrt ((pE + eE) ^ 2 - neutronMass ^ 2)

theorem tot_ge : 2000 ≤ pE + eE := by
  have h1 : (1000 : ℝ) ≤ pE := le_fermi' _ _
  have h2 : (1000 : ℝ) ≤ eE := le_fermi' _ _
  linarith

theorem fermi_inv (m E : ℝ) (hm : m ^ 2 ≤ E ^ 2) (hE : 0 ≤ E) :
    fermiEnergy m (Real.sqrt (E ^ 2 - m ^ 2)) = E := by
  unfold fermiEnergy
  rw [Real.sq_sqrt (sub_nonneg.2 hm)]
  have e : m ^ 2 + (E ^ 2 - m ^ 2) = E ^ 2 := by ring
  rw [e, Real.sqrt_sq hE]

theorem tot_sq : (4000000 : ℝ) ≤ (pE + eE) ^ 2 := by
  nlinarith [tot_ge]

theorem nm_sq : neutronMass ^ 2 < 4000000 := by
  unfold neutronMass
  norm_num

theorem sKn_pos : 0 < sKn := by
  unfold sKn
  apply Real.sqrt_pos.2
  linarith [tot_sq, nm_sq]

theorem sKn_mu : neutronMu sKn = pE + eE := by
  unfold neutronMu sKn
  apply fermi_inv
  · linarith [tot_sq, nm_sq]
  · linarith [tot_ge]

theorem sK_nonneg {y : ℝ} (hy : 0 ≤ y) : ∀ i : Fin 5, 0 ≤ sK y i := by
  intro i
  fin_cases i
  · show (0 : ℝ) ≤ 1000
    norm_num
  · show (0 : ℝ) ≤ 1000
    norm_num
  · show (0 : ℝ) ≤ 0
    exact le_refl _
  · show (0 : ℝ) ≤ y
    exact hy
  · show (0 : ℝ) ≤ 0
    exact le_refl _

theorem sK_sea {x y : ℝ} (h : 0 < y → x = fermiEnergy 938 y) :
    ∀ i : Fin 5, 0 < sK y i →
      Odd (sj i) ∧ sMu x i = fermiEnergy (sm i) (sK y i) := by
  intro i
  fin_cases i
  · intro _
    show Odd (1 : ℕ) ∧ pE = fermiEnergy (938272 / 1000) 1000
    exact ⟨⟨0, by norm_num⟩, rfl⟩
  · intro _
    show Odd (1 : ℕ) ∧ eE = fermiEnergy (511 / 1000) 1000
    exact ⟨⟨0, by norm_num⟩, rfl⟩
  · intro h0
    have h1 : (0 : ℝ) < 0 := h0
    exact absurd h1 (lt_irrefl _)
  · intro h0
    have h1 : 0 < y := h0
    show Odd (1 : ℕ) ∧ x = fermiEnergy 938 y
    exact ⟨⟨0, by norm_num⟩, h h1⟩
  · intro h0
    have h1 : (0 : ℝ) < 0 := h0
    exact absurd h1 (lt_irrefl _)

theorem sK_empty {x y : ℝ} (h : y = 0 → x ≤ 938) :
    ∀ i : Fin 5, sK y i = 0 → sMu x i ≤ sm i := by
  intro i
  fin_cases i
  · intro h0
    have h1 : (1000 : ℝ) = 0 := h0
    norm_num at h1
  · intro h0
    have h1 : (1000 : ℝ) = 0 := h0
    norm_num at h1
  · intro _
    show (0 : ℝ) ≤ 0
    exact le_refl _
  · intro h0
    have h1 : y = 0 := h0
    show x ≤ 938
    exact h h1
  · intro _
    show (0 : ℝ) ≤ 0
    exact le_refl _

theorem sMu_vis (x : ℝ) : ∀ i : Fin 5, ¬ (i = 3) →
    sMu x i = (sb i : ℝ) * (pE + eE) - (sc i : ℝ) * eE := by
  intro i
  fin_cases i
  · intro _
    show pE = ((1 : ℤ) : ℝ) * (pE + eE) - ((1 : ℤ) : ℝ) * eE
    push_cast
    ring
  · intro _
    show eE = ((0 : ℤ) : ℝ) * (pE + eE) - ((-1 : ℤ) : ℝ) * eE
    push_cast
    ring
  · intro _
    show (0 : ℝ) = ((0 : ℤ) : ℝ) * (pE + eE) - ((0 : ℤ) : ℝ) * eE
    push_cast
    ring
  · intro h
    exact absurd rfl h
  · intro _
    show (0 : ℝ) = ((0 : ℤ) : ℝ) * (pE + eE) - ((0 : ℤ) : ℝ) * eE
    push_cast
    ring

theorem sMu_beta (x : ℝ) : (betaCh.map (sMu x)).sum = pE + eE := by
  show (Multiset.map (sMu x) (Multiset.cons 0 (Multiset.cons 1 {2}))).sum = _
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_singleton]
  show pE + (eE + 0) = pE + eE
  ring

theorem sMu_dark (x : ℝ) : (darkCh.map (sMu x)).sum = x := by
  show (Multiset.map (sMu x) (Multiset.cons 3 {4})).sum = _
  rw [Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  show x + 0 = x
  ring

theorem sMu_bal {b x : ℝ} (hb : 0 < sR b darkCh → x = pE + eE)
    (s : Multiset (Fin 5)) (hs : 0 < sR b s) : (s.map (sMu x)).sum = pE + eE := by
  rcases sR_supp hs with h | h
  · rw [h]
    exact sMu_beta x
  · rw [h] at hs
    rw [h, sMu_dark]
    exact hb hs

theorem sample_eq (b : ℝ) (h0 : 0 ≤ b) (h1 : b < 1) (x y : ℝ) (hy : 0 ≤ y)
    (hsea : 0 < y → x = fermiEnergy 938 y) (hemp : y = 0 → x ≤ 938)
    (hb : 0 < sR b darkCh → x = pE + eE) :
    (sample b h0 h1).ColdEquilibrium sKn eE (sMu x) (sK y) where
  kn_pos := sKn_pos
  k_nonneg := sK_nonneg hy
  sea := sK_sea hsea
  empty := sK_empty hemp
  visible := by
    intro i hi
    rw [sKn_mu]
    exact sMu_vis x i hi
  balance := by
    intro s hs
    rw [sKn_mu]
    exact sMu_bal hb s hs

theorem zero_dark : sR 0 darkCh = 0 := by
  unfold sR
  rw [if_neg dark_ne_beta, if_pos rfl]
  norm_num

theorem zero_mem_of {s : Multiset (Fin 5)} (h : 0 < sR 0 s) : (0 : Fin 5) ∈ s := by
  rcases sR_supp h with h1 | h1
  · rw [h1]
    exact zero_mem_beta
  · exfalso
    rw [h1, zero_dark] at h
    exact lt_irrefl _ h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨sample 0 (le_refl 0) (by norm_num), ?_⟩
  intro h
  have hq : (sample 0 (le_refl 0) (by norm_num)).ColdEquilibrium sKn eE (sMu 0) (sK 0) := by
    apply sample_eq
    · exact le_refl _
    · intro h0
      exact absurd h0 (lt_irrefl _)
    · intro _
      norm_num
    · intro h0
      rw [zero_dark] at h0
      exact absurd h0 (lt_irrefl _)
  obtain ⟨s, hs, hd, _⟩ := h _ _ _ _ hq
  exact hd.2 (zero_mem_of hs)

/-- Equilibria do exist in a world where the hypothesis holds. -/
theorem nonvacuous : ∃ w, Hypothesis w ∧
    ∃ (kn mue : ℝ) (mu k : Fin w.n → ℝ), w.ColdEquilibrium kn mue mu k := by
  refine ⟨sample (1 / 100) (by norm_num) (by norm_num), ?_, ?_⟩
  · unfold Hypothesis
    rw [sample_branching]
    constructor <;> norm_num
  · have hm : (938 : ℝ) ^ 2 < (pE + eE) ^ 2 := by
      have h2 : (938 : ℝ) ^ 2 < 4000000 := by norm_num
      linarith [tot_sq]
    have hpos : 0 < Real.sqrt ((pE + eE) ^ 2 - 938 ^ 2) :=
      Real.sqrt_pos.2 (sub_pos.2 hm)
    refine ⟨sKn, eE, sMu (pE + eE), sK (Real.sqrt ((pE + eE) ^ 2 - 938 ^ 2)), ?_⟩
    apply sample_eq
    · exact hpos.le
    · intro _
      exact (fermi_inv 938 (pE + eE) hm.le (by linarith [tot_ge])).symm
    · intro h0
      exact absurd h0 (ne_of_gt hpos)
    · intro _
      rfl
