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
open Classical in
/-- Visible baryon number of a final state: the summed baryon number of its non-dark products. -/
def World.visBaryon (w : World) (s : Multiset (Fin w.n)) : ℤ :=
  (s.map (fun i => if w.dark i then 0 else w.baryon i)).sum

/-- Total rate of neutron decays whose visible final state carries no positive baryon number. -/
def World.lostBaryonRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | w.visBaryon s ≤ 0} w.rate s

/-- At least half a percent of all neutron decays remove baryon number from the visible world. -/
def Result (w : World) : Prop := w.totalRate / 200 ≤ w.lostBaryonRate

-- @@ Proof
theorem sum_nonpos_int (m : Multiset ℤ) (h : ∀ x ∈ m, x ≤ 0) : m.sum ≤ 0 := by
  revert h
  refine Multiset.induction_on m ?_ ?_
  · intro _
    simp
  · intro a t ih h
    rw [Multiset.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    linarith

theorem sum_nonneg_real (m : Multiset ℝ) (h : ∀ x ∈ m, 0 ≤ x) : 0 ≤ m.sum := by
  revert h
  refine Multiset.induction_on m ?_ ?_
  · intro _
    simp
  · intro a t ih h
    rw [Multiset.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    linarith

theorem mass_lt_of_mem (w : World) {s : Multiset (Fin w.n)} (hp : 0 < w.rate s)
    {i : Fin w.n} (hi : i ∈ s) : w.mass i < neutronMass := by
  have he := w.energy_cons s hp
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [Multiset.map_cons, Multiset.sum_cons] at he
  have h0 : 0 ≤ (t.map w.mass).sum := by
    apply sum_nonneg_real
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact w.mass_nonneg j
  linarith

theorem dark_lost (w : World) (s : Multiset (Fin w.n)) (hd : w.DarkDecay s)
    (hp : 0 < w.rate s) : w.visBaryon s ≤ 0 := by
  unfold World.visBaryon
  apply sum_nonpos_int
  intro x hx
  rw [Multiset.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  split_ifs with hdi
  · exact le_refl _
  · by_contra hpos
    have hb : 0 < w.baryon i := not_le.mp hpos
    have hm : w.mass i < neutronMass := mass_lt_of_mem w hp hi
    have he := w.light_baryon i hdi hb hm
    apply hd.2
    rw [← he]
    exact hi

theorem ind_nonneg (w : World) (S : Set (Multiset (Fin w.n))) (s : Multiset (Fin w.n)) :
    0 ≤ Set.indicator S w.rate s :=
  Set.indicator_nonneg (fun a _ => w.rate_nonneg a) s

theorem ind_le_rate (w : World) (S : Set (Multiset (Fin w.n))) (s : Multiset (Fin w.n)) :
    Set.indicator S w.rate s ≤ w.rate s := by
  by_cases h : s ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_apply_eq_zero.2 (fun hm => absurd hm h)]
    exact w.rate_nonneg s

theorem darkRate_le_lost (w : World) : w.darkRate ≤ w.lostBaryonRate := by
  have hpt : ∀ s, Set.indicator {s | w.DarkDecay s} w.rate s
      ≤ Set.indicator {s | w.visBaryon s ≤ 0} w.rate s := by
    intro s
    by_cases hd : s ∈ {s | w.DarkDecay s}
    · rw [Set.indicator_of_mem hd]
      rcases (w.rate_nonneg s).lt_or_eq with hp | hz
      · have hm : s ∈ {s | w.visBaryon s ≤ 0} := dark_lost w s hd hp
        rw [Set.indicator_of_mem hm]
      · rw [← hz]
        exact ind_nonneg w _ s
    · rw [Set.indicator_apply_eq_zero.2 (fun hm => absurd hm hd)]
      exact ind_nonneg w _ s
  have hf : Summable (Set.indicator {s | w.DarkDecay s} w.rate) :=
    Summable.of_nonneg_of_le (ind_nonneg w _) (ind_le_rate w _) w.rate_summable
  have hg : Summable (Set.indicator {s | w.visBaryon s ≤ 0} w.rate) :=
    Summable.of_nonneg_of_le (ind_nonneg w _) (ind_le_rate w _) w.rate_summable
  unfold World.darkRate World.lostBaryonRate
  exact hasSum_le hpt hf.hasSum hg.hasSum

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨h1, -⟩
  have htot_nn : 0 ≤ w.totalRate := tsum_nonneg w.rate_nonneg
  have htot : 0 < w.totalRate := by
    rcases htot_nn.lt_or_eq with h | h
    · exact h
    · exfalso
      unfold World.darkBranching at h1
      rw [← h, div_zero] at h1
      norm_num at h1
  have hdark : w.totalRate / 200 ≤ w.darkRate := by
    unfold World.darkBranching at h1
    rw [le_div_iff₀ htot] at h1
    linarith
  have hle : w.darkRate ≤ w.lostBaryonRate := darkRate_le_lost w
  unfold Result
  linarith

theorem visBaryon_beta (w : World) :
    w.visBaryon {w.proton, w.electron, w.antineutrino} = 1 := by
  simp [World.visBaryon, w.proton_visible, w.electron_visible, w.antineutrino_visible,
    w.proton_baryon, w.electron_baryon, w.antineutrino_baryon]

def w0 : World := sample 0 (by norm_num) (by norm_num)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  intro h
  have hz : ∀ s, Set.indicator {s | w0.visBaryon s ≤ 0} w0.rate s = 0 := by
    intro s
    apply Set.indicator_apply_eq_zero.2
    intro hs
    have hs' : w0.visBaryon s ≤ 0 := hs
    by_cases hb : s = betaCh
    · exfalso
      have e : w0.visBaryon betaCh = 1 := visBaryon_beta w0
      rw [hb, e] at hs'
      norm_num at hs'
    · show sR 0 s = 0
      unfold sR
      split_ifs <;> first | (exfalso; exact hb ‹_›) | norm_num
  have hl : w0.lostBaryonRate = 0 := by
    unfold World.lostBaryonRate
    exact (tsum_congr hz).trans tsum_zero
  have ht : w0.totalRate = 1 := by
    show (∑' s : Multiset (Fin 5), sR 0 s) = 1
    exact (sR_hasSum 0).tsum_eq
  unfold Result at h
  rw [ht, hl] at h
  norm_num at h
