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
/-- A final state emitting a dark particle that carries baryon number at least one
(under the assignment `B`) and is lighter than the neutron. -/
def World.DarkBaryonEmission (w : World) (B : Fin w.n → ℤ) (s : Multiset (Fin w.n)) : Prop :=
  ∃ i ∈ s, w.dark i ∧ 1 ≤ B i ∧ w.mass i < neutronMass

/-- Total rate of decays emitting such a light dark baryon. -/
def World.darkBaryonRate (w : World) (B : Fin w.n → ℤ) : ℝ :=
  ∑' s, Set.indicator {s | w.DarkBaryonEmission B s} w.rate s

/-- For every baryon-number assignment that agrees with the visible one and is conserved
in every occurring decay, at least 1/200 of neutron decays emit a dark baryon lighter
than the neutron. -/
def Result (w : World) : Prop :=
  ∀ B : Fin w.n → ℤ, (∀ i, ¬ w.dark i → B i = w.baryon i) →
    (∀ s, 0 < w.rate s → (s.map B).sum = 1) →
    w.totalRate / 200 ≤ w.darkBaryonRate B

-- @@ Proof
theorem mass_le_sum (w : World) (s : Multiset (Fin w.n)) (i : Fin w.n) (hi : i ∈ s) :
    w.mass i ≤ (s.map w.mass).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [Multiset.map_cons, Multiset.sum_cons]
  have ht : 0 ≤ (t.map w.mass).sum := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 hx
    exact w.mass_nonneg a)
  linarith

theorem sum_nonpos_of {α : Type*} (s : Multiset α) (f : α → ℤ) (h : ∀ i ∈ s, f i ≤ 0) :
    (s.map f).sum ≤ 0 := by
  revert h
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ih h
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have h2 := ih (fun i hi => h i (Multiset.mem_cons.2 (Or.inr hi)))
    linarith

theorem visible_nonpos (w : World) (s : Multiset (Fin w.n)) (hp : 0 < w.rate s)
    (hnp : w.proton ∉ s) (i : Fin w.n) (hi : i ∈ s) (hv : ¬ w.dark i) :
    w.baryon i ≤ 0 := by
  by_contra hb
  have hb' : 0 < w.baryon i := not_le.mp hb
  have hm : w.mass i < neutronMass :=
    lt_of_le_of_lt (mass_le_sum w s i hi) (w.energy_cons s hp)
  have he := w.light_baryon i hv hb' hm
  rw [he] at hi
  exact hnp hi

theorem dark_baryon (w : World) (B : Fin w.n → ℤ) (hB : ∀ i, ¬ w.dark i → B i = w.baryon i)
    (hc : ∀ s, 0 < w.rate s → (s.map B).sum = 1) (s : Multiset (Fin w.n))
    (hp : 0 < w.rate s) (hD : w.DarkDecay s) : w.DarkBaryonEmission B s := by
  have hD' : (∃ i ∈ s, w.dark i) ∧ w.proton ∉ s := hD
  unfold World.DarkBaryonEmission
  by_contra hn
  have hall : ∀ i ∈ s, B i ≤ 0 := by
    intro i hi
    by_cases hd : w.dark i
    · by_contra hb
      have hb0 : 0 < B i := not_le.mp hb
      have hb' : 1 ≤ B i := by
        first
        | omega
        | linarith
      exact hn ⟨i, hi, hd, hb', lt_of_le_of_lt (mass_le_sum w s i hi) (w.energy_cons s hp)⟩
    · rw [hB i hd]
      exact visible_nonpos w s hp hD'.2 i hi hd
  have h1 := sum_nonpos_of s B hall
  have h2 := hc s hp
  linarith

theorem ind_nonneg (w : World) (S : Set (Multiset (Fin w.n))) (s : Multiset (Fin w.n)) :
    0 ≤ S.indicator w.rate s := by
  by_cases h : s ∈ S
  · rw [Set.indicator_of_mem h]
    exact w.rate_nonneg s
  · have e : S.indicator w.rate s = 0 := Set.indicator_apply_eq_zero.2 (fun h' => absurd h' h)
    exact le_of_eq e.symm

theorem ind_le (w : World) (S : Set (Multiset (Fin w.n))) (s : Multiset (Fin w.n)) :
    S.indicator w.rate s ≤ w.rate s := by
  by_cases h : s ∈ S
  · exact le_of_eq (Set.indicator_of_mem h _)
  · have e : S.indicator w.rate s = 0 := Set.indicator_apply_eq_zero.2 (fun h' => absurd h' h)
    rw [e]
    exact w.rate_nonneg s

theorem ind_summable (w : World) (S : Set (Multiset (Fin w.n))) :
    Summable (S.indicator w.rate) := by
  first
  | exact Summable.of_nonneg_of_le (ind_nonneg w S) (ind_le w S) w.rate_summable
  | exact w.rate_summable.indicator S

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  unfold Result
  intro B hB hc
  have hpos : 0 < w.totalRate := by
    have hle : w.rate {w.proton, w.electron, w.antineutrino} ≤ w.totalRate := by
      unfold World.totalRate
      first
      | exact le_hasSum w.rate_summable.hasSum _ (fun j _ => w.rate_nonneg j)
      | exact w.rate_summable.le_tsum _ (fun j _ => w.rate_nonneg j)
    exact lt_of_lt_of_le w.beta_pos hle
  have h1 : (1 : ℝ) / 200 ≤ w.darkRate / w.totalRate := hH.1
  have e : w.darkRate / w.totalRate * w.totalRate = w.darkRate := by
    first
    | exact div_mul_cancel₀ w.darkRate (ne_of_gt hpos)
    | field_simp
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  rw [e] at h2
  have hle : ∀ s, Set.indicator {s | w.DarkDecay s} w.rate s ≤
      Set.indicator {s | w.DarkBaryonEmission B s} w.rate s := by
    intro s
    rcases lt_or_eq_of_le (w.rate_nonneg s) with hp | hp
    · by_cases hD : s ∈ {s | w.DarkDecay s}
      · have hS : s ∈ {s | w.DarkBaryonEmission B s} := dark_baryon w B hB hc s hp hD
        exact le_of_eq (by rw [Set.indicator_of_mem hD, Set.indicator_of_mem hS])
      · have e1 : Set.indicator {s | w.DarkDecay s} w.rate s = 0 :=
          Set.indicator_apply_eq_zero.2 (fun h => absurd h hD)
        rw [e1]
        exact ind_nonneg w _ s
    · have e1 : Set.indicator {s | w.DarkDecay s} w.rate s = 0 :=
        Set.indicator_apply_eq_zero.2 (fun _ => hp.symm)
      rw [e1]
      exact ind_nonneg w _ s
  have hs1 := ind_summable w {s | w.DarkDecay s}
  have hs2 := ind_summable w {s | w.DarkBaryonEmission B s}
  have hcmp : w.darkRate ≤ w.darkBaryonRate B := by
    unfold World.darkRate World.darkBaryonRate
    first
    | exact Summable.tsum_le_tsum hle hs1 hs2
    | exact tsum_le_tsum hle hs1 hs2
    | exact tsum_mono hs1 hs2 hle
  linarith

theorem no_dark_baryon_rate (w : World) (B : Fin w.n → ℤ)
    (h : ∀ s, 0 < w.rate s → ¬ w.DarkBaryonEmission B s) : w.darkBaryonRate B = 0 := by
  have hz : ∀ s, Set.indicator {s | w.DarkBaryonEmission B s} w.rate s = 0 := by
    intro s
    apply Set.indicator_apply_eq_zero.2
    intro hs
    rcases lt_or_eq_of_le (w.rate_nonneg s) with hp | hp
    · exact absurd hs (h s hp)
    · exact hp.symm
  unfold World.darkBaryonRate
  exact (tsum_congr hz).trans tsum_zero

def w0 : World := sample 0 (le_refl 0) (by norm_num)

theorem w0_supp (s : Multiset (Fin w0.n)) (hp : 0 < w0.rate s) : s = betaCh := by
  have hp' : 0 < sR 0 s := hp
  rcases sR_supp hp' with h | h
  · exact h
  · exfalso
    rw [h] at hp'
    unfold sR at hp'
    rw [if_neg dark_ne_beta, if_pos rfl] at hp'
    norm_num at hp'

theorem sb_three : ∀ i : Fin 5, i = 3 → ¬ (1 ≤ sb i) := by
  decide

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  intro h
  unfold Result at h
  have hB : ∀ i, ¬ w0.dark i → sb i = w0.baryon i := fun i _ => rfl
  have hc : ∀ s, 0 < w0.rate s → (s.map sb).sum = 1 := by
    intro s hp
    rw [w0_supp s hp]
    exact baryon_beta
  have hz : w0.darkBaryonRate sb = 0 := by
    apply no_dark_baryon_rate
    intro s _ hE
    unfold World.DarkBaryonEmission at hE
    obtain ⟨i, _, hd, hb, _⟩ := hE
    exact absurd hb (sb_three i hd)
  have ht : w0.totalRate = 1 := by
    show (∑' s : Multiset (Fin 5), sR 0 s) = 1
    exact (sR_hasSum 0).tsum_eq
  have hr := h sb hB hc
  rw [hz, ht] at hr
  norm_num at hr
