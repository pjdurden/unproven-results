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
-- Visible baryon number of a final state: baryon number carried by its non-dark products.
def World.visBaryon (w : World) (s : Multiset (Fin w.n)) : ℝ :=
  (s.map (fun j => if w.dark j then (0 : ℝ) else (w.baryon j : ℝ))).sum

/-- Over any collection of decay channels, the rate-weighted visible baryon number
produced is at most 199/200 of the neutron's total decay rate. -/
def Result (w : World) : Prop :=
  ∀ F : Finset (Multiset (Fin w.n)),
    ∑ s ∈ F, w.rate s * w.visBaryon s ≤ (199 / 200) * w.totalRate

-- @@ Proof
theorem msum_nonneg {α : Type} (s : Multiset α) (f : α → ℝ)
    (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ (s.map f).sum := by
  revert h
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ih h
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have h2 := ih (fun x hx => h x (Multiset.mem_cons.2 (Or.inr hx)))
    linarith

theorem msum_nonpos {α : Type} (s : Multiset α) (f : α → ℝ)
    (h : ∀ x ∈ s, f x ≤ 0) : (s.map f).sum ≤ 0 := by
  revert h
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ih h
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have h2 := ih (fun x hx => h x (Multiset.mem_cons.2 (Or.inr hx)))
    linarith

theorem cons_of_mem {α : Type} [DecidableEq α] {s : Multiset α} {a : α} (h : a ∈ s) :
    ∃ t, s = a ::ₘ t :=
  ⟨s.erase a, (Multiset.cons_erase h).symm⟩

theorem le_msum {α : Type} (s : Multiset α) (f : α → ℝ)
    (h : ∀ x ∈ s, 0 ≤ f x) {a : α} (ha : a ∈ s) : f a ≤ (s.map f).sum := by
  classical
  obtain ⟨t, rfl⟩ := cons_of_mem ha
  rw [Multiset.map_cons, Multiset.sum_cons]
  have := msum_nonneg t f (fun x hx => h x (Multiset.mem_cons.2 (Or.inr hx)))
  linarith

theorem mem_light (w : World) {s : Multiset (Fin w.n)} (hs : 0 < w.rate s)
    {j : Fin w.n} (hj : j ∈ s) : w.mass j < neutronMass :=
  lt_of_le_of_lt (le_msum s w.mass (fun x _ => w.mass_nonneg x) hj) (w.energy_cons s hs)

theorem vis_pos (w : World) {s : Multiset (Fin w.n)} (hs : 0 < w.rate s) :
    ∀ j ∈ s, ¬ w.dark j → 0 < w.baryon j → j = w.proton :=
  fun j hj hd hb => w.light_baryon j hd hb (mem_light w hs hj)

theorem one_proton (w : World) {t : Multiset (Fin w.n)}
    (hs : 0 < w.rate (w.proton ::ₘ t)) : w.proton ∉ t := by
  intro h2
  obtain ⟨u, rfl⟩ := cons_of_mem h2
  have hm := w.energy_cons _ hs
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
    w.proton_mass] at hm
  have h0 := msum_nonneg u w.mass (fun x _ => w.mass_nonneg x)
  unfold neutronMass at hm
  linarith

theorem vb_nonpos (w : World) (s : Multiset (Fin w.n))
    (hv : ∀ j ∈ s, ¬ w.dark j → 0 < w.baryon j → j = w.proton)
    (hp : w.proton ∉ s) : w.visBaryon s ≤ 0 := by
  unfold World.visBaryon
  apply msum_nonpos
  intro j hj
  try dsimp only
  split_ifs with hd
  · exact le_refl _
  · by_contra hpos
    have hb : (0 : ℝ) < (w.baryon j : ℝ) := not_le.mp hpos
    have hb' : 0 < w.baryon j := by exact_mod_cast hb
    have e := hv j hj hd hb'
    rw [e] at hj
    exact hp hj

theorem vb_le_one (w : World) (t : Multiset (Fin w.n))
    (hs : 0 < w.rate (w.proton ::ₘ t)) : w.visBaryon (w.proton ::ₘ t) ≤ 1 := by
  have hv := vis_pos w hs
  have hp := one_proton w hs
  have ht : w.visBaryon t ≤ 0 :=
    vb_nonpos w t (fun j hj => hv j (Multiset.mem_cons.2 (Or.inr hj))) hp
  unfold World.visBaryon at ht ⊢
  rw [Multiset.map_cons, Multiset.sum_cons]
  try dsimp only
  rw [if_neg w.proton_visible, w.proton_baryon]
  push_cast
  linarith

theorem term_le (w : World) (s : Multiset (Fin w.n)) :
    w.rate s * w.visBaryon s ≤ Set.indicator {s | w.proton ∈ s} w.rate s := by
  by_cases hr : 0 < w.rate s
  · by_cases hp : w.proton ∈ s
    · have e1 : Set.indicator {s | w.proton ∈ s} w.rate s = w.rate s :=
        Set.indicator_of_mem (show s ∈ {s | w.proton ∈ s} from hp) _
      rw [e1]
      obtain ⟨t, rfl⟩ := cons_of_mem hp
      have h1 := vb_le_one w t hr
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      linarith
    · have h0 : Set.indicator {s | w.proton ∈ s} w.rate s = 0 :=
        Set.indicator_apply_eq_zero.2 (fun h => absurd (show w.proton ∈ s from h) hp)
      rw [h0]
      have h1 := vb_nonpos w s (vis_pos w hr) hp
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      linarith
  · have h0 : w.rate s = 0 := le_antisymm (not_lt.1 hr) (w.rate_nonneg s)
    rw [h0, zero_mul]
    exact Set.indicator_nonneg (fun x _ => w.rate_nonneg x) s

theorem split_le (w : World) (s : Multiset (Fin w.n)) :
    Set.indicator {s | w.proton ∈ s} w.rate s
      + Set.indicator {s | w.DarkDecay s} w.rate s ≤ w.rate s := by
  by_cases hp : w.proton ∈ s
  · have e1 : Set.indicator {s | w.proton ∈ s} w.rate s = w.rate s :=
      Set.indicator_of_mem (show s ∈ {s | w.proton ∈ s} from hp) _
    have h0 : Set.indicator {s | w.DarkDecay s} w.rate s = 0 :=
      Set.indicator_apply_eq_zero.2 (fun h => absurd hp (show w.DarkDecay s from h).2)
    linarith
  · have h0 : Set.indicator {s | w.proton ∈ s} w.rate s = 0 :=
      Set.indicator_apply_eq_zero.2 (fun h => absurd (show w.proton ∈ s from h) hp)
    by_cases hd : w.DarkDecay s
    · have e1 : Set.indicator {s | w.DarkDecay s} w.rate s = w.rate s :=
        Set.indicator_of_mem (show s ∈ {s | w.DarkDecay s} from hd) _
      linarith
    · have h1 : Set.indicator {s | w.DarkDecay s} w.rate s = 0 :=
        Set.indicator_apply_eq_zero.2 (fun h => absurd (show w.DarkDecay s from h) hd)
      have h2 := w.rate_nonneg s
      linarith

theorem ind_le (w : World) (P : Set (Multiset (Fin w.n))) (s : Multiset (Fin w.n)) :
    Set.indicator P w.rate s ≤ w.rate s := by
  by_cases h : s ∈ P
  · exact le_of_eq (Set.indicator_of_mem h _)
  · have h0 : Set.indicator P w.rate s = 0 :=
      Set.indicator_apply_eq_zero.2 (fun h' => absurd h' h)
    have h2 := w.rate_nonneg s
    linarith

theorem ind_summable (w : World) (P : Set (Multiset (Fin w.n))) :
    Summable (Set.indicator P w.rate) := by
  first
  | exact w.rate_summable.indicator P
  | exact Summable.of_nonneg_of_le
      (fun s => Set.indicator_nonneg (fun x _ => w.rate_nonneg x) s)
      (ind_le w P) w.rate_summable

theorem total_pos (w : World) : 0 < w.totalRate := by
  have h := le_hasSum w.rate_summable.hasSum {w.proton, w.electron, w.antineutrino}
    (fun j _ => w.rate_nonneg j)
  exact lt_of_lt_of_le w.beta_pos h

theorem proton_dark_le (w : World) : w.protonRate + w.darkRate ≤ w.totalRate := by
  have hP := (ind_summable w {s | w.proton ∈ s}).hasSum
  have hD := (ind_summable w {s | w.DarkDecay s}).hasSum
  exact hasSum_le (fun s => split_le w s) (hP.add hD) w.rate_summable.hasSum

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH F
  have htot := total_pos w
  have hb : 1 / 200 * w.totalRate ≤ w.darkRate := by
    have h := hH.1
    unfold World.darkBranching at h
    first
    | exact (le_div_iff₀ htot).1 h
    | exact (le_div_iff htot).1 h
  have hpd := proton_dark_le w
  have hsum : ∑ s ∈ F, w.rate s * w.visBaryon s ≤ w.protonRate := by
    calc ∑ s ∈ F, w.rate s * w.visBaryon s
        ≤ ∑ s ∈ F, Set.indicator {s | w.proton ∈ s} w.rate s :=
          Finset.sum_le_sum (fun s _ => term_le w s)
      _ ≤ w.protonRate :=
          sum_le_hasSum F (fun s _ => Set.indicator_nonneg (fun x _ => w.rate_nonneg x) s)
            (ind_summable w _).hasSum
  linarith

theorem vis_beta (w : World) :
    w.visBaryon {w.proton, w.electron, w.antineutrino} = 1 := by
  unfold World.visBaryon
  show (Multiset.map _ (w.proton ::ₘ w.electron ::ₘ {w.antineutrino})).sum = 1
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]
  rw [if_neg w.proton_visible, if_neg w.electron_visible, if_neg w.antineutrino_visible,
    w.proton_baryon, w.electron_baryon, w.antineutrino_baryon]
  norm_num

def w0 : World := sample 0 (by norm_num) (by norm_num)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  intro h
  have hF := h {({w0.proton, w0.electron, w0.antineutrino} : Multiset (Fin w0.n))}
  rw [Finset.sum_singleton, vis_beta, mul_one] at hF
  have hr : w0.rate {w0.proton, w0.electron, w0.antineutrino} = 1 := by
    show sR 0 betaCh = 1
    unfold sR
    rw [if_pos rfl, if_neg dark_ne_beta.symm]
    norm_num
  have ht : w0.totalRate = 1 := by
    show (∑' s : Multiset (Fin 5), sR 0 s) = 1
    exact (sR_hasSum 0).tsum_eq
  rw [hr, ht] at hF
  norm_num at hF
