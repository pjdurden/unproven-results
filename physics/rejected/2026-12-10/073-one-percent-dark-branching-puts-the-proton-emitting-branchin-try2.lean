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
/-- Fraction of neutron decays whose final state contains a proton. -/
def World.protonBranching (w : World) : ℝ := w.protonRate / w.totalRate

/-- The proton-emitting branching fraction rounds to 99 percent. -/
def Result (w : World) : Prop :=
  197 / 200 < w.protonBranching ∧ w.protonBranching ≤ 199 / 200

-- @@ Proof
theorem sum_map_nonpos' {α : Type*} (f : α → ℤ) (s : Multiset α) :
    (∀ i ∈ s, f i ≤ 0) → (s.map f).sum ≤ 0 := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ih h
    rw [Multiset.map_cons, Multiset.sum_cons]
    have ha : f a ≤ 0 := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have ht : (t.map f).sum ≤ 0 := ih (fun i hi => h i (Multiset.mem_cons.2 (Or.inr hi)))
    linarith

theorem exists_pos_of_sum_one {α : Type*} (s : Multiset α) (f : α → ℤ)
    (h : (s.map f).sum = 1) : ∃ i ∈ s, 0 < f i := by
  by_contra hn
  push_neg at hn
  have := sum_map_nonpos' f s hn
  linarith

theorem sum_map_nonneg' {α : Type*} (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Multiset α) :
    0 ≤ (s.map f).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a t ih
    rw [Multiset.map_cons, Multiset.sum_cons]
    linarith [hf a]

theorem le_sum_map' {α : Type*} (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Multiset α)
    (i : α) (hi : i ∈ s) : f i ≤ (s.map f).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [Multiset.map_cons, Multiset.sum_cons]
  linarith [sum_map_nonneg' f hf t]

theorem proton_or_dark (w : World) (s : Multiset (Fin w.n)) (hs : 0 < w.rate s)
    (hp : w.proton ∉ s) : w.DarkDecay s := by
  refine ⟨?_, hp⟩
  by_contra hd
  push_neg at hd
  have hb := w.baryon_cons s hs hd
  obtain ⟨i, hi, hpos⟩ := exists_pos_of_sum_one s w.baryon hb
  have hm : w.mass i < neutronMass :=
    lt_of_le_of_lt (le_sum_map' w.mass w.mass_nonneg s i hi) (w.energy_cons s hs)
  have he := w.light_baryon i (hd i hi) hpos hm
  rw [he] at hi
  exact hp hi

theorem rate_split (w : World) (s : Multiset (Fin w.n)) :
    w.rate s = Set.indicator {t | w.proton ∈ t} w.rate s
      + Set.indicator {t | w.DarkDecay t} w.rate s := by
  by_cases hp : w.proton ∈ s
  · have hm : s ∈ {t : Multiset (Fin w.n) | w.proton ∈ t} := hp
    have e1 : Set.indicator {t | w.proton ∈ t} w.rate s = w.rate s := by
      rw [Set.indicator_of_mem hm]
    have e2 : Set.indicator {t | w.DarkDecay t} w.rate s = 0 :=
      Set.indicator_apply_eq_zero.2 (fun h => absurd hp (show w.DarkDecay s from h).2)
    linarith
  · have e1 : Set.indicator {t | w.proton ∈ t} w.rate s = 0 :=
      Set.indicator_apply_eq_zero.2 (fun h => absurd (show w.proton ∈ s from h) hp)
    rcases (w.rate_nonneg s).lt_or_eq with h | h
    · have hm : s ∈ {t : Multiset (Fin w.n) | w.DarkDecay t} := proton_or_dark w s h hp
      have e2 : Set.indicator {t | w.DarkDecay t} w.rate s = w.rate s := by
        rw [Set.indicator_of_mem hm]
      linarith
    · have e2 : Set.indicator {t | w.DarkDecay t} w.rate s = 0 :=
        Set.indicator_apply_eq_zero.2 (fun _ => h.symm)
      linarith

theorem ind_summable (w : World) (A : Set (Multiset (Fin w.n))) :
    Summable (Set.indicator A w.rate) := by
  refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) w.rate_summable
  · by_cases h : s ∈ A
    · have e : Set.indicator A w.rate s = w.rate s := by rw [Set.indicator_of_mem h]
      linarith [w.rate_nonneg s]
    · have e : Set.indicator A w.rate s = 0 :=
        Set.indicator_apply_eq_zero.2 (fun h' => absurd h' h)
      linarith
  · by_cases h : s ∈ A
    · have e : Set.indicator A w.rate s = w.rate s := by rw [Set.indicator_of_mem h]
      linarith
    · have e : Set.indicator A w.rate s = 0 :=
        Set.indicator_apply_eq_zero.2 (fun h' => absurd h' h)
      linarith [w.rate_nonneg s]

theorem rate_partition (w : World) : w.protonRate + w.darkRate = w.totalRate := by
  have h1 := (ind_summable w {t | w.proton ∈ t}).hasSum
  have h2 := (ind_summable w {t | w.DarkDecay t}).hasSum
  have h := h1.add h2
  have e : (fun s => Set.indicator {t | w.proton ∈ t} w.rate s
      + Set.indicator {t | w.DarkDecay t} w.rate s) = w.rate := by
    funext s
    exact (rate_split w s).symm
  rw [e] at h
  unfold World.protonRate World.darkRate World.totalRate
  exact h.tsum_eq.symm

theorem branching_sum (w : World) (hT : w.totalRate ≠ 0) :
    w.protonBranching = 1 - w.darkBranching := by
  have hp : w.protonRate = w.totalRate - w.darkRate := by
    linarith [rate_partition w]
  unfold World.protonBranching World.darkBranching
  rw [hp, sub_div, div_self hT]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨h1, h2⟩ := hw
  have hT : w.totalRate ≠ 0 := by
    intro h0
    have hz : w.darkBranching = 0 := by
      unfold World.darkBranching
      rw [h0, div_zero]
    rw [hz] at h1
    norm_num at h1
  have e := branching_sum w hT
  unfold Result
  rw [e]
  constructor <;> linarith

theorem needs : ∃ w, ¬ Result w := by
  have h0 : (0 : ℝ) ≤ 0 := le_refl _
  have h1 : (0 : ℝ) < 1 := by norm_num
  refine ⟨sample 0 h0 h1, ?_⟩
  intro hr
  unfold Result at hr
  have ht : (sample 0 h0 h1).totalRate = 1 := by
    show (∑' s : Multiset (Fin 5), sR 0 s) = 1
    exact (sR_hasSum 0).tsum_eq
  have hT : (sample 0 h0 h1).totalRate ≠ 0 := by
    rw [ht]
    norm_num
  have e := branching_sum _ hT
  rw [e, sample_branching] at hr
  obtain ⟨_, h2⟩ := hr
  norm_num at h2

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hw
  unfold Result at hw
  obtain ⟨h1, h2⟩ := hw
  have hT : w.totalRate ≠ 0 := by
    intro h0
    have hz : w.protonBranching = 0 := by
      unfold World.protonBranching
      rw [h0, div_zero]
    rw [hz] at h1
    norm_num at h1
  have e := branching_sum w hT
  unfold Hypothesis
  rw [e] at h1 h2
  constructor <;> linarith
