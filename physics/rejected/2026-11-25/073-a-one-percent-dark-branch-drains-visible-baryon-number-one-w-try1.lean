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
/-- Baryon number of a species if visible, zero if dark. -/
def World.visOne (w : World) (i : Fin w.n) : ℤ :=
  if w.dark i then 0 else w.baryon i

open Classical in
/-- Baryon number of a species if dark, zero if visible. -/
def World.darkOne (w : World) (i : Fin w.n) : ℤ :=
  if w.dark i then w.baryon i else 0

/-- Visible baryon number of a final state. -/
def World.visB (w : World) (s : Multiset (Fin w.n)) : ℤ := (s.map w.visOne).sum

/-- Dark baryon number of a final state. -/
def World.darkB (w : World) (s : Multiset (Fin w.n)) : ℤ := (s.map w.darkOne).sum

/-- Baryon number is conserved in every decay of the neutron, dark ones included. -/
def World.BaryonConserved (w : World) : Prop :=
  ∀ s, 0 < w.rate s → (s.map w.baryon).sum = 1

/-- At least 0.5 percent of decays leave no net visible baryon number; and if total baryon
number is conserved, the dark sector never receives negative baryon number, receives at least
one unit in at least 0.5 percent of decays, and contains a baryon lighter than the neutron. -/
def Result (w : World) : Prop :=
  w.totalRate / 200 ≤ ∑' s, Set.indicator {s | w.visB s ≤ 0} w.rate s ∧
  (w.BaryonConserved →
    (∀ s, 0 < w.rate s → 0 ≤ w.darkB s) ∧
    w.totalRate / 200 ≤ ∑' s, Set.indicator {s | 1 ≤ w.darkB s} w.rate s ∧
    ∃ i, w.dark i ∧ 0 < w.baryon i ∧ w.mass i < neutronMass)

-- @@ Proof
theorem visOne_dark (w : World) {i : Fin w.n} (h : w.dark i) : w.visOne i = 0 := by
  unfold World.visOne
  exact if_pos h

theorem visOne_vis (w : World) {i : Fin w.n} (h : ¬ w.dark i) :
    w.visOne i = w.baryon i := by
  unfold World.visOne
  exact if_neg h

theorem darkOne_dark (w : World) {i : Fin w.n} (h : w.dark i) :
    w.darkOne i = w.baryon i := by
  unfold World.darkOne
  exact if_pos h

theorem darkOne_vis (w : World) {i : Fin w.n} (h : ¬ w.dark i) : w.darkOne i = 0 := by
  unfold World.darkOne
  exact if_neg h

theorem visB_cons (w : World) (a : Fin w.n) (t : Multiset (Fin w.n)) :
    w.visB (Multiset.cons a t) = w.visOne a + w.visB t := by
  unfold World.visB
  rw [Multiset.map_cons, Multiset.sum_cons]

theorem darkB_cons (w : World) (a : Fin w.n) (t : Multiset (Fin w.n)) :
    w.darkB (Multiset.cons a t) = w.darkOne a + w.darkB t := by
  unfold World.darkB
  rw [Multiset.map_cons, Multiset.sum_cons]

theorem visB_add_darkB (w : World) (s : Multiset (Fin w.n)) :
    w.visB s + w.darkB s = (s.map w.baryon).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [World.visB, World.darkB]
  | cons a t ih =>
    rw [visB_cons, darkB_cons, Multiset.map_cons, Multiset.sum_cons]
    have h : w.visOne a + w.darkOne a = w.baryon a := by
      by_cases hd : w.dark a
      · rw [visOne_dark w hd, darkOne_dark w hd, zero_add]
      · rw [visOne_vis w hd, darkOne_vis w hd, add_zero]
    linarith

theorem visB_nonpos_of (w : World) (t : Multiset (Fin w.n)) :
    (∀ i ∈ t, ¬ w.dark i → w.baryon i ≤ 0) → w.visB t ≤ 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    intro _
    simp [World.visB]
  | cons a t ih =>
    intro h
    have h1 := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have h2 := h a (Multiset.mem_cons_self a t)
    rw [visB_cons]
    by_cases hd : w.dark a
    · rw [visOne_dark w hd]
      linarith
    · rw [visOne_vis w hd]
      have h3 := h2 hd
      linarith

theorem darkB_nonpos_of (w : World) (t : Multiset (Fin w.n)) :
    (∀ i ∈ t, w.dark i → w.baryon i ≤ 0) → w.darkB t ≤ 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    intro _
    simp [World.darkB]
  | cons a t ih =>
    intro h
    have h1 := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have h2 := h a (Multiset.mem_cons_self a t)
    rw [darkB_cons]
    by_cases hd : w.dark a
    · rw [darkOne_dark w hd]
      have h3 := h2 hd
      linarith
    · rw [darkOne_vis w hd]
      linarith

theorem massSum_nonneg (w : World) (t : Multiset (Fin w.n)) :
    0 ≤ (t.map w.mass).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact add_nonneg (w.mass_nonneg a) ih

theorem mem_light (w : World) {s : Multiset (Fin w.n)} (hs : 0 < w.rate s)
    {i : Fin w.n} (hi : i ∈ s) : w.mass i < neutronMass := by
  have h := w.energy_cons s hs
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hi
  rw [ht, Multiset.map_cons, Multiset.sum_cons] at h
  have h2 := massSum_nonneg w t
  linarith

theorem light_nonpos (w : World) {s : Multiset (Fin w.n)} (hs : 0 < w.rate s)
    {i : Fin w.n} (hi : i ∈ s) (hp : i ≠ w.proton) (hv : ¬ w.dark i) :
    w.baryon i ≤ 0 := by
  by_contra hb
  exact hp (w.light_baryon i hv (not_le.1 hb) (mem_light w hs hi))

theorem visB_nonpos (w : World) {s : Multiset (Fin w.n)} (hs : 0 < w.rate s)
    (hp : w.proton ∉ s) : w.visB s ≤ 0 := by
  apply visB_nonpos_of
  intro i hi hv
  apply light_nonpos w hs hi _ hv
  intro e
  rw [e] at hi
  exact hp hi

theorem visB_le_one (w : World) {s : Multiset (Fin w.n)} (hs : 0 < w.rate s) :
    w.visB s ≤ 1 := by
  by_cases hp : w.proton ∈ s
  · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hp
    have hpt : w.proton ∉ t := by
      intro hq
      obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hq
      have h := w.energy_cons s hs
      rw [ht, hu, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.sum_cons, w.proton_mass] at h
      have h2 := massSum_nonneg w u
      unfold neutronMass at h
      linarith
    have h0 : w.visB t ≤ 0 := by
      apply visB_nonpos_of
      intro i hi hv
      have his : i ∈ s := by
        rw [ht]
        exact Multiset.mem_cons_of_mem hi
      apply light_nonpos w hs his _ hv
      intro e
      rw [e] at hi
      exact hpt hi
    rw [ht, visB_cons, visOne_vis w w.proton_visible, w.proton_baryon]
    linarith
  · have h := visB_nonpos w hs hp
    linarith

theorem rate_ge (w : World) (A : Set (Multiset (Fin w.n)))
    (hA : ∀ s, 0 < w.rate s → w.DarkDecay s → s ∈ A) :
    w.darkRate ≤ ∑' s, Set.indicator A w.rate s := by
  unfold World.darkRate
  have key : ∀ s, Set.indicator {s | w.DarkDecay s} w.rate s
      ≤ Set.indicator A w.rate s := by
    intro s
    have hn : 0 ≤ Set.indicator A w.rate s :=
      Set.indicator_nonneg (fun x _ => w.rate_nonneg x) s
    by_cases hd : w.DarkDecay s
    · have hm : s ∈ {s | w.DarkDecay s} := hd
      have e1 : Set.indicator {s | w.DarkDecay s} w.rate s = w.rate s :=
        Set.indicator_of_mem hm w.rate
      rw [e1]
      rcases lt_or_eq_of_le (w.rate_nonneg s) with h0 | h0
      · exact (Set.indicator_of_mem (hA s h0 hd) w.rate).ge
      · exact h0.symm.le.trans hn
    · have e1 : Set.indicator {s | w.DarkDecay s} w.rate s = 0 := by
        apply Set.indicator_apply_eq_zero.2
        intro hm
        exact absurd hm hd
      rw [e1]
      exact hn
  exact hasSum_le key
    (w.rate_summable.indicator {s | w.DarkDecay s}).hasSum
    (w.rate_summable.indicator A).hasSum

theorem dark_bound (w : World) (h : Hypothesis w) :
    0 < w.totalRate ∧ w.totalRate / 200 ≤ w.darkRate := by
  have h1 : 1 / 200 ≤ w.darkBranching := h.1
  have h0 : 0 ≤ w.totalRate := tsum_nonneg w.rate_nonneg
  unfold World.darkBranching at h1
  rcases lt_or_eq_of_le h0 with e | e
  · refine ⟨e, ?_⟩
    have h2 := (le_div_iff₀ e).1 h1
    linarith
  · exfalso
    rw [← e, div_zero] at h1
    norm_num at h1

theorem exists_dark (w : World) (h : 0 < w.darkRate) :
    ∃ s, 0 < w.rate s ∧ w.DarkDecay s := by
  by_contra hn
  have h1 := rate_ge w ∅ (fun s h0 hd => (hn ⟨s, h0, hd⟩).elim)
  have z : ∑' s, Set.indicator (∅ : Set (Multiset (Fin w.n))) w.rate s = 0 := by
    simp
  rw [z] at h1
  linarith

theorem darkB_ge_one (w : World) (hc : w.BaryonConserved) {s : Multiset (Fin w.n)}
    (hs : 0 < w.rate s) (hD : w.DarkDecay s) : 1 ≤ w.darkB s := by
  have h1 := visB_add_darkB w s
  have h2 : (s.map w.baryon).sum = 1 := hc s hs
  have h3 := visB_nonpos w hs hD.2
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨ht, hd⟩ := dark_bound w h
  unfold Result
  refine ⟨?_, fun hc => ⟨?_, ?_, ?_⟩⟩
  · exact hd.trans (rate_ge w {s | w.visB s ≤ 0}
      (fun s hs hD => visB_nonpos w hs hD.2))
  · intro s hs
    have h1 := visB_add_darkB w s
    have h2 : (s.map w.baryon).sum = 1 := hc s hs
    have h3 := visB_le_one w hs
    linarith
  · exact hd.trans (rate_ge w {s | 1 ≤ w.darkB s}
      (fun s hs hD => darkB_ge_one w hc hs hD))
  · have hpos : 0 < w.darkRate := by linarith
    obtain ⟨s, hs, hD⟩ := exists_dark w hpos
    have h1 := darkB_ge_one w hc hs hD
    by_contra hn
    have h2 : w.darkB s ≤ 0 := by
      apply darkB_nonpos_of
      intro i hi hdi
      by_contra hb
      exact hn ⟨i, hdi, not_le.1 hb, mem_light w hs hi⟩
    linarith

theorem sb_dark_zero : ∀ i : Fin 5, i = 3 → ¬ 0 < sb i := by
  decide

theorem sample_zero_conserved :
    ∀ s : Multiset (Fin 5), 0 < sR 0 s → (s.map sb).sum = 1 := by
  intro s hs
  rcases sR_supp hs with h | h
  · rw [h]
    exact baryon_beta
  · exfalso
    rw [h] at hs
    unfold sR at hs
    rw [if_neg dark_ne_beta, if_pos rfl] at hs
    norm_num at hs

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨sample 0 (by norm_num) (by norm_num), ?_⟩
  intro hr
  unfold Result at hr
  obtain ⟨_, _, i, hd, hb, _⟩ := hr.2 sample_zero_conserved
  exact sb_dark_zero i hd hb
