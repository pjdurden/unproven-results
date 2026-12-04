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
/-- The beam lifetime exceeds the bottle lifetime by a factor in [200/199, 200/197). -/
def Result (w : World) : Prop :=
  200 / 199 * w.bottleLifetime ≤ w.beamLifetime ∧
    w.beamLifetime < 200 / 197 * w.bottleLifetime

-- @@ Proof
theorem exists_pos_of_sum_pos {α : Type*} (f : α → ℤ) (s : Multiset α)
    (h : 0 < (s.map f).sum) : ∃ i ∈ s, 0 < f i := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h
    by_cases ha : 0 < f a
    · exact ⟨a, Multiset.mem_cons.2 (Or.inl rfl), ha⟩
    · obtain ⟨i, hi, hfi⟩ := ih (by omega)
      exact ⟨i, Multiset.mem_cons.2 (Or.inr hi), hfi⟩

theorem sum_map_nonneg' {α : Type*} (f : α → ℝ) (hf : ∀ j, 0 ≤ f j) (t : Multiset α) :
    0 ≤ (t.map f).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    linarith [hf a]

theorem le_sum_map {α : Type*} (f : α → ℝ) (hf : ∀ j, 0 ≤ f j) (s : Multiset α) (i : α)
    (hi : i ∈ s) : f i ≤ (s.map f).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [Multiset.map_cons, Multiset.sum_cons]
  linarith [sum_map_nonneg' f hf t]

theorem visible_has_proton (w : World) (s : Multiset (Fin w.n)) (hs : 0 < w.rate s)
    (hv : ∀ i ∈ s, ¬ w.dark i) : w.proton ∈ s := by
  have hb := w.baryon_cons s hs hv
  obtain ⟨i, hi, hbi⟩ := exists_pos_of_sum_pos w.baryon s (by omega)
  have hm : w.mass i < neutronMass :=
    lt_of_le_of_lt (le_sum_map w.mass w.mass_nonneg s i hi) (w.energy_cons s hs)
  have he := w.light_baryon i (hv i hi) hbi hm
  rw [← he]
  exact hi

theorem ind_nonneg (w : World) (S : Set (Multiset (Fin w.n))) (s : Multiset (Fin w.n)) :
    0 ≤ S.indicator w.rate s := by
  by_cases h : s ∈ S
  · rw [Set.indicator_of_mem h]
    exact w.rate_nonneg s
  · exact le_of_eq (Set.indicator_apply_eq_zero.2 (fun h' => absurd h' h)).symm

theorem rate_split (w : World) (s : Multiset (Fin w.n)) :
    w.rate s = Set.indicator {s | w.proton ∈ s} w.rate s
      + Set.indicator {s | w.DarkDecay s} w.rate s := by
  by_cases hp : w.proton ∈ s
  · have h1 : Set.indicator {s | w.proton ∈ s} w.rate s = w.rate s :=
      Set.indicator_of_mem (show s ∈ {s | w.proton ∈ s} from hp) w.rate
    have h2 : Set.indicator {s | w.DarkDecay s} w.rate s = 0 := by
      apply Set.indicator_apply_eq_zero.2
      intro hd
      have hd' : w.DarkDecay s := hd
      unfold World.DarkDecay at hd'
      exact absurd hp hd'.2
    rw [h1, h2, add_zero]
  · have h1 : Set.indicator {s | w.proton ∈ s} w.rate s = 0 :=
      Set.indicator_apply_eq_zero.2 (fun h => absurd h hp)
    rw [h1, zero_add]
    by_cases hr : 0 < w.rate s
    · have hdk : w.DarkDecay s := by
        show (∃ i ∈ s, w.dark i) ∧ w.proton ∉ s
        refine ⟨?_, hp⟩
        by_contra hn
        push_neg at hn
        exact hp (visible_has_proton w s hr hn)
      exact (Set.indicator_of_mem (show s ∈ {s | w.DarkDecay s} from hdk) w.rate).symm
    · have h0 : w.rate s = 0 := le_antisymm (not_lt.1 hr) (w.rate_nonneg s)
      rw [Set.indicator_apply_eq_zero.2 (fun _ => h0)]
      exact h0

theorem proton_summable (w : World) :
    Summable (Set.indicator {s | w.proton ∈ s} w.rate) :=
  Summable.of_nonneg_of_le (fun s => ind_nonneg w _ s)
    (fun s => by
      have h := rate_split w s
      have h' := ind_nonneg w {s | w.DarkDecay s} s
      linarith)
    w.rate_summable

theorem dark_summable (w : World) :
    Summable (Set.indicator {s | w.DarkDecay s} w.rate) :=
  Summable.of_nonneg_of_le (fun s => ind_nonneg w _ s)
    (fun s => by
      have h := rate_split w s
      have h' := ind_nonneg w {s | w.proton ∈ s} s
      linarith)
    w.rate_summable

theorem total_split (w : World) : w.totalRate = w.protonRate + w.darkRate := by
  have h0 := (proton_summable w).hasSum.add (dark_summable w).hasSum
  have e : w.rate = fun s => Set.indicator {s | w.proton ∈ s} w.rate s
      + Set.indicator {s | w.DarkDecay s} w.rate s := funext (rate_split w)
  have h : HasSum w.rate (w.protonRate + w.darkRate) := by
    rw [e]
    exact h0
  exact h.tsum_eq

theorem total_nonneg (w : World) : 0 ≤ w.totalRate := by
  unfold World.totalRate
  exact tsum_nonneg w.rate_nonneg

theorem proton_nonneg (w : World) : 0 ≤ w.protonRate := by
  unfold World.protonRate
  exact tsum_nonneg (fun s => ind_nonneg w _ s)

theorem dark_nonneg (w : World) : 0 ≤ w.darkRate := by
  unfold World.darkRate
  exact tsum_nonneg (fun s => ind_nonneg w _ s)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨hB1, hB2⟩ := hw
  have hsplit := total_split w
  have hT0 := total_nonneg w
  have hD0 := dark_nonneg w
  unfold World.darkBranching at hB1 hB2
  have hTne : w.totalRate ≠ 0 := by
    intro h
    rw [h, div_zero] at hB1
    norm_num at hB1
  have hT : 0 < w.totalRate := lt_of_le_of_ne hT0 (Ne.symm hTne)
  have hx : w.darkRate / w.totalRate * w.totalRate = w.darkRate := by
    first | (field_simp; done) | (field_simp; ring)
  have hlo := mul_le_mul_of_nonneg_right hB1 hT.le
  have hhi := mul_lt_mul_of_pos_right hB2 hT
  rw [hx] at hlo hhi
  have hP : 0 < w.protonRate := by linarith
  unfold Result World.beamLifetime World.bottleLifetime
  constructor
  · have e : 200 / 199 * (1 / w.totalRate) = 1 / (199 / 200 * w.totalRate) := by
      first | (field_simp; done) | (field_simp; ring)
    rw [e]
    exact one_div_le_one_div_of_le hP (by linarith)
  · have e : 200 / 197 * (1 / w.totalRate) = 1 / (197 / 200 * w.totalRate) := by
      first | (field_simp; done) | (field_simp; ring)
    rw [e]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hw
  obtain ⟨h1, h2⟩ := hw
  unfold World.beamLifetime World.bottleLifetime at h1 h2
  have hsplit := total_split w
  have hT0 := total_nonneg w
  have hP0 := proton_nonneg w
  have hD0 := dark_nonneg w
  have hT : 0 < w.totalRate := by
    rcases lt_or_eq_of_le hT0 with h | h
    · exact h
    · exfalso
      rw [← h, div_zero, mul_zero] at h2
      linarith [one_div_nonneg.2 hP0]
  have hTne : w.totalRate ≠ 0 := hT.ne'
  have hP : 0 < w.protonRate := by
    rcases lt_or_eq_of_le hP0 with h | h
    · exact h
    · exfalso
      rw [← h, div_zero] at h1
      have h3 : 0 < 1 / w.totalRate := one_div_pos.2 hT
      linarith
  have hlo : w.protonRate ≤ 199 / 200 * w.totalRate := by
    by_contra hc
    push_neg at hc
    have h3 := one_div_lt_one_div_of_lt (by linarith : (0 : ℝ) < 199 / 200 * w.totalRate) hc
    have e : 200 / 199 * (1 / w.totalRate) = 1 / (199 / 200 * w.totalRate) := by
      first | (field_simp; done) | (field_simp; ring)
    linarith
  have hhi : 197 / 200 * w.totalRate < w.protonRate := by
    by_contra hc
    push_neg at hc
    have h3 := one_div_le_one_div_of_le hP hc
    have e : 200 / 197 * (1 / w.totalRate) = 1 / (197 / 200 * w.totalRate) := by
      first | (field_simp; done) | (field_simp; ring)
    linarith
  have hx : w.darkRate / w.totalRate * w.totalRate = w.darkRate := by
    first | (field_simp; done) | (field_simp; ring)
  unfold Hypothesis World.darkBranching
  constructor
  · by_contra hc
    push_neg at hc
    have h3 := mul_lt_mul_of_pos_right hc hT
    rw [hx] at h3
    linarith
  · by_contra hc
    push_neg at hc
    have h3 := mul_le_mul_of_nonneg_right hc hT.le
    rw [hx] at h3
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨sample 0 (by norm_num) (by norm_num), fun h => ?_⟩
  have hh := reverse _ h
  unfold Hypothesis at hh
  rw [sample_branching] at hh
  norm_num at hh
