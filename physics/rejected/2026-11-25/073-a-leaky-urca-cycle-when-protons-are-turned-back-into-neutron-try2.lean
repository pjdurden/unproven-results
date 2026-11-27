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
/-- A population of `n` neutrons and `p` protons in an environment that converts protons
back to neutrons at a rate `k t`, at least `κ > 0`. `P` counts all protons emitted so far. -/
structure World.Cycle (w : World) (κ : ℝ) (k n p P : ℝ → ℝ) : Prop where
  floor_pos : 0 < κ
  floor_le : ∀ t, 0 ≤ t → κ ≤ k t
  n_nonneg : ∀ t, 0 ≤ t → 0 ≤ n t
  p_nonneg : ∀ t, 0 ≤ t → 0 ≤ p t
  dn : ∀ t, 0 ≤ t → HasDerivAt n (-w.totalRate * n t + k t * p t) t
  dp : ∀ t, 0 ≤ t → HasDerivAt p (w.protonRate * n t - k t * p t) t
  dP : ∀ t, 0 ≤ t → HasDerivAt P (w.protonRate * n t) t
  P_zero : P 0 = 0
  start : 0 < n 0 + p 0

/-- In every such cycle visible baryons vanish exponentially, with two-sided bounds, and the
number of protons emitted over all time is finite, between 197/3 and 199 per initial baryon. -/
def Result (w : World) : Prop :=
  ∀ (κ : ℝ) (k n p P : ℝ → ℝ), w.Cycle κ k n p P →
    (∀ t, 0 ≤ t →
      (n 0 + p 0) * Real.exp (-(3 / 200 * w.totalRate * t)) ≤ n t + p t ∧
      n t + p t ≤ 400 / 399 * (n 0 + p 0) *
        Real.exp (-(min κ w.totalRate / 400 * t))) ∧
    ∃ L : ℝ, Filter.Tendsto P Filter.atTop (nhds L) ∧
      197 / 3 * (n 0 + p 0) < L ∧ L ≤ 199 * (n 0 + p 0)

-- @@ Proof
theorem sum_nonpos_aux {α : Type} (f : α → ℤ) (s : Multiset α) :
    (∀ i ∈ s, f i ≤ 0) → (s.map f).sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    linarith

theorem sum_nonneg_aux {α : Type} (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Multiset α) :
    0 ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := hf a
    linarith

theorem le_sum_aux {α : Type} (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Multiset α) (i : α)
    (hi : i ∈ s) : f i ≤ (s.map f).sum := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hi
  rw [ht, Multiset.map_cons, Multiset.sum_cons]
  have h1 := sum_nonneg_aux f hf t
  linarith

theorem dark_of_no_proton (w : World) (s : Multiset (Fin w.n)) (hs : 0 < w.rate s)
    (hp : w.proton ∉ s) : w.DarkDecay s := by
  refine ⟨?_, hp⟩
  by_contra hn
  have hv : ∀ i ∈ s, ¬ w.dark i := fun i hi hd => hn ⟨i, hi, hd⟩
  have hb := w.baryon_cons s hs hv
  have hex : ∃ i ∈ s, 0 < w.baryon i := by
    by_contra h
    have hle : ∀ i ∈ s, w.baryon i ≤ 0 := by
      intro i hi
      by_contra hc
      exact h ⟨i, hi, not_le.1 hc⟩
    have h2 := sum_nonpos_aux w.baryon s hle
    rw [hb] at h2
    norm_num at h2
  obtain ⟨i, hi, hib⟩ := hex
  have hm : w.mass i < neutronMass :=
    lt_of_le_of_lt (le_sum_aux w.mass w.mass_nonneg s i hi) (w.energy_cons s hs)
  have he : i = w.proton := w.light_baryon i (hv i hi) hib hm
  apply hp
  rw [← he]
  exact hi

theorem split (w : World) : w.protonRate + w.darkRate = w.totalRate := by
  classical
  have h1 : Summable (Set.indicator {s | w.proton ∈ s} w.rate) :=
    w.rate_summable.indicator _
  have h2 : Summable (Set.indicator {s | w.DarkDecay s} w.rate) :=
    w.rate_summable.indicator _
  have h3 := (h1.hasSum.add h2.hasSum).tsum_eq
  have e : ∀ s, Set.indicator {s | w.proton ∈ s} w.rate s
      + Set.indicator {s | w.DarkDecay s} w.rate s = w.rate s := by
    intro s
    by_cases hp : w.proton ∈ s
    · have hd : ¬ w.DarkDecay s := by
        intro h
        obtain ⟨_, h2⟩ := h
        exact h2 hp
      have m1 : s ∈ {s | w.proton ∈ s} := hp
      have m2 : s ∉ {s | w.DarkDecay s} := hd
      rw [Set.indicator_of_mem m1, Set.indicator_of_notMem m2, add_zero]
    · have m1 : s ∉ {s | w.proton ∈ s} := hp
      by_cases hd : w.DarkDecay s
      · have m2 : s ∈ {s | w.DarkDecay s} := hd
        rw [Set.indicator_of_notMem m1, Set.indicator_of_mem m2, zero_add]
      · have m2 : s ∉ {s | w.DarkDecay s} := hd
        rw [Set.indicator_of_notMem m1, Set.indicator_of_notMem m2, add_zero]
        rcases lt_or_eq_of_le (w.rate_nonneg s) with h | h
        · exact absurd (dark_of_no_proton w s h hp) hd
        · exact h
  have e2 : (∑' s, (Set.indicator {s | w.proton ∈ s} w.rate s
      + Set.indicator {s | w.DarkDecay s} w.rate s)) = ∑' s, w.rate s :=
    tsum_congr e
  unfold World.protonRate World.darkRate World.totalRate
  rw [← e2]
  exact h3.symm

theorem total_pos (w : World) : 0 < w.totalRate := by
  have h : w.rate {w.proton, w.electron, w.antineutrino} ≤ w.totalRate := by
    unfold World.totalRate
    first
      | exact le_hasSum w.rate_summable.hasSum _ (fun j _ => w.rate_nonneg j)
      | exact w.rate_summable.le_tsum _ (fun j _ => w.rate_nonneg j)
  exact lt_of_lt_of_le w.beta_pos h

theorem dark_nonneg (w : World) : 0 ≤ w.darkRate := by
  unfold World.darkRate
  exact tsum_nonneg (fun s => Set.indicator_nonneg (fun a _ => w.rate_nonneg a) s)

theorem proton_nonneg (w : World) : 0 ≤ w.protonRate := by
  unfold World.protonRate
  exact tsum_nonneg (fun s => Set.indicator_nonneg (fun a _ => w.rate_nonneg a) s)

theorem deriv_exp_aux (c x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (c * y)) (Real.exp (c * x) * c) x := by
  have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
    have h := (hasDerivAt_id' x).const_mul c
    rw [mul_one] at h
    exact h
  exact h1.exp

theorem gron (f f' : ℝ → ℝ) (c : ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t → f' t ≤ -c * f t) (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ f 0 * Real.exp (-(c * t)) := by
  have hg : ∀ x, 0 ≤ x → HasDerivAt (fun y => f y * Real.exp (c * y))
      (f' x * Real.exp (c * x) + f x * (Real.exp (c * x) * c)) x := by
    intro x hx
    exact (hf x hx).mul (deriv_exp_aux c x)
  have hanti : AntitoneOn (fun y => f y * Real.exp (c * y)) (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    · intro x hx
      have hx' : (0 : ℝ) ≤ x := hx
      exact (hg x hx').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (0 : ℝ) < x := hx
      exact (hg x hx'.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (0 : ℝ) < x := hx
      rw [(hg x hx'.le).deriv]
      have h2 := mul_le_mul_of_nonneg_right (h x hx'.le) (Real.exp_pos (c * x)).le
      nlinarith [h2]
  have h0 : f t * Real.exp (c * t) ≤ f 0 * Real.exp (c * 0) :=
    hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  have h1 : Real.exp (c * t) * Real.exp (-(c * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : f t = (f t * Real.exp (c * t)) * Real.exp (-(c * t)) := by
    rw [mul_assoc, h1, mul_one]
  calc f t = (f t * Real.exp (c * t)) * Real.exp (-(c * t)) := h2
    _ ≤ f 0 * Real.exp (-(c * t)) := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le

theorem const_aux (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f 0 t) (t : ℝ) (ht : 0 ≤ t) :
    f t = f 0 := by
  have hz : ∀ s : ℝ, 0 ≤ s → (0 : ℝ) ≤ -0 * f s := by
    intro s _
    simp
  have hz' : ∀ s : ℝ, 0 ≤ s → (0 : ℝ) ≤ -0 * (-(f s)) := by
    intro s _
    simp
  have hd' : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun y => -(f y)) (0 : ℝ) s := by
    intro s hs
    have h := (hf s hs).neg
    exact HasDerivAt.congr_deriv h (by ring)
  have h1 : f t ≤ f 0 * Real.exp (-(0 * t)) := gron f (fun _ => 0) 0 hf hz t ht
  have h2 : -(f t) ≤ -(f 0) * Real.exp (-(0 * t)) :=
    gron (fun y => -(f y)) (fun _ => 0) 0 hd' hz' t ht
  have e : Real.exp (-(0 * t)) = 1 := by
    rw [zero_mul, neg_zero, Real.exp_zero]
  rw [e, mul_one] at h1 h2
  linarith

theorem tend_aux (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-(a * t))) Filter.atTop (nhds 0) := by
  have hb : Filter.Tendsto (fun t : ℝ => a * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
  first
    | exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hb
    | exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hb)

theorem core (G B κ : ℝ) (k n p P : ℝ → ℝ) (hG : 0 < G)
    (hlo : G / 200 ≤ G - B) (hhi : G - B < 3 / 200 * G) (hκ : 0 < κ)
    (hk : ∀ t, 0 ≤ t → κ ≤ k t) (hn : ∀ t, 0 ≤ t → 0 ≤ n t) (hp : ∀ t, 0 ≤ t → 0 ≤ p t)
    (dn : ∀ t, 0 ≤ t → HasDerivAt n (-G * n t + k t * p t) t)
    (dp : ∀ t, 0 ≤ t → HasDerivAt p (B * n t - k t * p t) t)
    (dP : ∀ t, 0 ≤ t → HasDerivAt P (B * n t) t)
    (P0 : P 0 = 0) (h0 : 0 < n 0 + p 0) :
    (∀ t, 0 ≤ t →
      (n 0 + p 0) * Real.exp (-(3 / 200 * G * t)) ≤ n t + p t ∧
      n t + p t ≤ 400 / 399 * (n 0 + p 0) * Real.exp (-(min κ G / 400 * t))) ∧
    ∃ L : ℝ, Filter.Tendsto P Filter.atTop (nhds L) ∧
      197 / 3 * (n 0 + p 0) < L ∧ L ≤ 199 * (n 0 + p 0) := by
  obtain ⟨m, hm⟩ : ∃ m, m = min κ G := ⟨_, rfl⟩
  rw [← hm]
  have hmpos : 0 < m := by
    rw [hm]
    exact lt_min hκ hG
  have hmκ : m ≤ κ := by
    rw [hm]
    exact min_le_left _ _
  have hmG : m ≤ G := by
    rw [hm]
    exact min_le_right _ _
  have hD : 0 < G - B := by linarith
  -- lower bound
  have lower : ∀ t, 0 ≤ t →
      (n 0 + p 0) * Real.exp (-(3 / 200 * G * t)) ≤ n t + p t := by
    intro t ht
    have hd : ∀ s, 0 ≤ s → HasDerivAt (fun y => -(n y + p y))
        (-((-G * n s + k s * p s) + (B * n s - k s * p s))) s := by
      intro s hs
      exact ((dn s hs).add (dp s hs)).neg
    have hh : ∀ s, 0 ≤ s → -((-G * n s + k s * p s) + (B * n s - k s * p s))
        ≤ -(3 / 200 * G) * (-(n s + p s)) := by
      intro s hs
      have e1 := mul_le_mul_of_nonneg_right hhi.le (hn s hs)
      have e2 := mul_nonneg hG.le (hp s hs)
      nlinarith [e1, e2]
    have g : -(n t + p t) ≤ -(n 0 + p 0) * Real.exp (-(3 / 200 * G * t)) :=
      gron (fun y => -(n y + p y))
        (fun s => -((-G * n s + k s * p s) + (B * n s - k s * p s)))
        (3 / 200 * G) hd hh t ht
    rw [neg_mul] at g
    exact neg_le_neg_iff.1 g
  -- upper bound
  have upper : ∀ t, 0 ≤ t →
      n t + p t ≤ 400 / 399 * (n 0 + p 0) * Real.exp (-(m / 400 * t)) := by
    intro t ht
    have hd : ∀ s, 0 ≤ s → HasDerivAt (fun y => (399 / 400 : ℝ) * n y + p y)
        ((399 / 400 : ℝ) * (-G * n s + k s * p s) + (B * n s - k s * p s)) s := by
      intro s hs
      exact ((dn s hs).const_mul (399 / 400 : ℝ)).add (dp s hs)
    have hh : ∀ s, 0 ≤ s →
        (399 / 400 : ℝ) * (-G * n s + k s * p s) + (B * n s - k s * p s)
        ≤ -(m / 400) * ((399 / 400 : ℝ) * n s + p s) := by
      intro s hs
      have hB : B ≤ 199 / 200 * G := by linarith
      have e1 := mul_le_mul_of_nonneg_right hB (hn s hs)
      have e2 := mul_le_mul_of_nonneg_right hmG (hn s hs)
      have e3 := mul_le_mul_of_nonneg_right (hmκ.trans (hk s hs)) (hp s hs)
      have e4 := mul_nonneg hmpos.le (hn s hs)
      nlinarith [e1, e2, e3, e4]
    have g : (399 / 400 : ℝ) * n t + p t
        ≤ ((399 / 400 : ℝ) * n 0 + p 0) * Real.exp (-(m / 400 * t)) :=
      gron (fun y => (399 / 400 : ℝ) * n y + p y)
        (fun s => (399 / 400 : ℝ) * (-G * n s + k s * p s) + (B * n s - k s * p s))
        (m / 400) hd hh t ht
    have hle : (399 / 400 : ℝ) * n 0 + p 0 ≤ n 0 + p 0 := by
      have := hn 0 le_rfl
      linarith
    have g2 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(m / 400 * t))).le
    have hpt := hp t ht
    have g3 : (399 / 400 : ℝ) * (n t + p t)
        ≤ (n 0 + p 0) * Real.exp (-(m / 400 * t)) := by linarith
    have e : 400 / 399 * (n 0 + p 0) * Real.exp (-(m / 400 * t))
        = 400 / 399 * ((n 0 + p 0) * Real.exp (-(m / 400 * t))) := by ring
    rw [e]
    linarith
  refine ⟨fun t ht => ⟨lower t ht, upper t ht⟩, ?_⟩
  -- visible baryon number tends to zero
  have hN : Filter.Tendsto (fun t => n t + p t) Filter.atTop (nhds 0) := by
    have ha : 0 < m / 400 := by linarith
    have hT := (tend_aux (m / 400) ha).const_mul (400 / 399 * (n 0 + p 0))
    rw [mul_zero] at hT
    refine squeeze_zero' ?_ ?_ hT
    · exact (Filter.eventually_ge_atTop (0 : ℝ)).mono
        (fun t ht => add_nonneg (hn t ht) (hp t ht))
    · exact (Filter.eventually_ge_atTop (0 : ℝ)).mono (fun t ht => upper t ht)
  -- conserved quantity
  have hcons : ∀ t, 0 ≤ t → (G - B) * P t + B * (n t + p t) = B * (n 0 + p 0) := by
    intro t ht
    have hd : ∀ s, 0 ≤ s →
        HasDerivAt (fun y => (G - B) * P y + B * (n y + p y)) 0 s := by
      intro s hs
      have h := ((dP s hs).const_mul (G - B)).add
        (((dn s hs).add (dp s hs)).const_mul B)
      exact HasDerivAt.congr_deriv h (by ring)
    have h : (G - B) * P t + B * (n t + p t) = (G - B) * P 0 + B * (n 0 + p 0) :=
      const_aux (fun y => (G - B) * P y + B * (n y + p y)) hd t ht
    rw [P0, mul_zero, zero_add] at h
    exact h
  have hPeq : ∀ t, 0 ≤ t →
      B / (G - B) * ((n 0 + p 0) - (n t + p t)) = P t := by
    intro t ht
    have h := hcons t ht
    rw [div_mul_eq_mul_div, div_eq_iff hD.ne']
    linarith
  have hlim : Filter.Tendsto (fun t => B / (G - B) * ((n 0 + p 0) - (n t + p t)))
      Filter.atTop (nhds (B / (G - B) * ((n 0 + p 0) - 0))) :=
    (tendsto_const_nhds.sub hN).const_mul (B / (G - B))
  refine ⟨B / (G - B) * ((n 0 + p 0) - 0), ?_, ?_, ?_⟩
  · refine Filter.Tendsto.congr' ?_ hlim
    exact (Filter.eventually_ge_atTop (0 : ℝ)).mono (fun t ht => hPeq t ht)
  · rw [sub_zero]
    have h : 197 / 3 < B / (G - B) := by
      rw [lt_div_iff₀ hD]
      linarith
    exact mul_lt_mul_of_pos_right h h0
  · rw [sub_zero]
    have h : B / (G - B) ≤ 199 := by
      rw [div_le_iff₀ hD]
      linarith
    exact mul_le_mul_of_nonneg_right h h0.le

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw κ k n p P hc
  have hG := total_pos w
  have hs := split w
  obtain ⟨h1, h2⟩ := hw
  unfold World.darkBranching at h1 h2
  rw [le_div_iff₀ hG] at h1
  rw [div_lt_iff₀ hG] at h2
  exact core w.totalRate w.protonRate κ k n p P hG (by linarith) (by linarith)
    hc.floor_pos hc.floor_le hc.n_nonneg hc.p_nonneg hc.dn hc.dp hc.dP hc.P_zero hc.start

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hr
  have hG := total_pos w
  have hs := split w
  have hdn := dark_nonneg w
  have hB := proton_nonneg w
  obtain ⟨G, hGe⟩ : ∃ G, G = w.totalRate := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B, B = w.protonRate := ⟨_, rfl⟩
  rw [← hGe] at hG hs
  rw [← hBe] at hs hB
  have key : G / 200 ≤ G - B ∧ G - B < 3 / 200 * G := by
    rcases lt_or_eq_of_le hdn with hpos | hzero
    · -- a positive dark rate: explicit exponential solution
      have hBG : B < G := by linarith
      obtain ⟨c, hc⟩ : ∃ c, c = (B - G) / 2 := ⟨_, rfl⟩
      have hcneg : c < 0 := by
        rw [hc]
        linarith
      have d1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun y : ℝ => Real.exp (c * y))
          (-w.totalRate * Real.exp (c * t) + (G + B) / 2 * Real.exp (c * t)) t := by
        intro t _
        refine HasDerivAt.congr_deriv (deriv_exp_aux c t) ?_
        rw [← hGe, hc]
        ring
      have d2 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun y : ℝ => Real.exp (c * y))
          (w.protonRate * Real.exp (c * t) - (G + B) / 2 * Real.exp (c * t)) t := by
        intro t _
        refine HasDerivAt.congr_deriv (deriv_exp_aux c t) ?_
        rw [← hBe, hc]
        ring
      have d3 : ∀ t : ℝ, 0 ≤ t →
          HasDerivAt (fun y : ℝ => B / c * (Real.exp (c * y) - 1))
          (w.protonRate * Real.exp (c * t)) t := by
        intro t _
        have h := ((deriv_exp_aux c t).sub_const 1).const_mul (B / c)
        refine HasDerivAt.congr_deriv h ?_
        rw [← hBe]
        have hBc : B / c * c = B := div_mul_cancel₀ B hcneg.ne
        calc B / c * (Real.exp (c * t) * c) = (B / c * c) * Real.exp (c * t) := by ring
          _ = B * Real.exp (c * t) := by rw [hBc]
      have hz : B / c * (Real.exp (c * 0) - 1) = 0 := by
        rw [mul_zero, Real.exp_zero, sub_self, mul_zero]
      have hst : 0 < Real.exp (c * 0) + Real.exp (c * 0) :=
        add_pos (Real.exp_pos _) (Real.exp_pos _)
      have hcyc : w.Cycle ((G + B) / 2) (fun _ => (G + B) / 2)
          (fun y => Real.exp (c * y)) (fun y => Real.exp (c * y))
          (fun y => B / c * (Real.exp (c * y) - 1)) :=
        { floor_pos := by linarith
          floor_le := fun _ _ => le_refl _
          n_nonneg := fun t _ => (Real.exp_pos (c * t)).le
          p_nonneg := fun t _ => (Real.exp_pos (c * t)).le
          dn := d1
          dp := d2
          dP := d3
          P_zero := hz
          start := hst }
      obtain ⟨_, L, hL, hL1, hL2⟩ := hr _ _ _ _ _ hcyc
      have hL1' : 197 / 3 * (Real.exp (c * 0) + Real.exp (c * 0)) < L := hL1
      have hL2' : L ≤ 199 * (Real.exp (c * 0) + Real.exp (c * 0)) := hL2
      rw [mul_zero, Real.exp_zero] at hL1' hL2'
      have hE : Filter.Tendsto (fun t : ℝ => Real.exp (c * t)) Filter.atTop (nhds 0) := by
        have h := tend_aux (-c) (by linarith)
        have e : (fun t : ℝ => Real.exp (c * t)) = fun t : ℝ => Real.exp (-(-c * t)) := by
          funext t
          have e1 : c * t = -(-c * t) := by ring
          rw [← e1]
        rw [e]
        exact h
      have hlim : Filter.Tendsto (fun t : ℝ => B / c * (Real.exp (c * t) - 1))
          Filter.atTop (nhds (B / c * (0 - 1))) :=
        (hE.sub tendsto_const_nhds).const_mul (B / c)
      have hLe : L = B / c * (0 - 1) := tendsto_nhds_unique hL hlim
      have hLc : L * c = -B := by
        have hBc : B / c * c = B := div_mul_cancel₀ B hcneg.ne
        calc L * c = -(B / c * c) := by
              rw [hLe]
              ring
          _ = -B := by rw [hBc]
      have a1 : 0 < (L - 197 / 3 * (1 + 1)) * (-c) :=
        mul_pos (by linarith) (by linarith)
      have a2 : 0 ≤ (199 * (1 + 1) - L) * (-c) :=
        mul_nonneg (by linarith) (by linarith)
      have b1 : 0 < B + 394 / 3 * c := by
        have e : (L - 197 / 3 * (1 + 1)) * (-c) = -(L * c) + 394 / 3 * c := by ring
        rw [e, hLc] at a1
        linarith
      have b2 : 0 ≤ -(398 * c) - B := by
        have e : (199 * (1 + 1) - L) * (-c) = L * c - 398 * c := by ring
        rw [e, hLc] at a2
        linarith
      rw [hc] at b1 b2
      constructor
      · linarith
      · linarith
    · -- no dark rate: the stationary cycle contradicts exponential loss
      exfalso
      have hBG : B = G := by linarith
      have d1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun _ : ℝ => (1 : ℝ))
          (-w.totalRate * 1 + G * 1) t := by
        intro t _
        refine HasDerivAt.congr_deriv (hasDerivAt_const t (1 : ℝ)) ?_
        rw [← hGe]
        ring
      have d2 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun _ : ℝ => (1 : ℝ))
          (w.protonRate * 1 - G * 1) t := by
        intro t _
        refine HasDerivAt.congr_deriv (hasDerivAt_const t (1 : ℝ)) ?_
        rw [← hBe, hBG]
        ring
      have d3 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun y : ℝ => B * y)
          (w.protonRate * 1) t := by
        intro t _
        rw [← hBe]
        exact (hasDerivAt_id' t).const_mul B
      have hz : B * (0 : ℝ) = 0 := mul_zero B
      have hst : (0 : ℝ) < 1 + 1 := by norm_num
      have hcyc : w.Cycle G (fun _ => G) (fun _ => 1) (fun _ => 1) (fun y => B * y) :=
        { floor_pos := hG
          floor_le := fun _ _ => le_refl _
          n_nonneg := fun _ _ => zero_le_one
          p_nonneg := fun _ _ => zero_le_one
          dn := d1
          dp := d2
          dP := d3
          P_zero := hz
          start := hst }
      obtain ⟨hb, _⟩ := hr _ _ _ _ _ hcyc
      have ht : 0 ≤ 400 / G := div_nonneg (by norm_num) hG.le
      have h2 : (1 : ℝ) + 1 ≤ 400 / 399 * (1 + 1) *
          Real.exp (-(min G w.totalRate / 400 * (400 / G))) := (hb (400 / G) ht).2
      have e : min G w.totalRate / 400 * (400 / G) = 1 := by
        rw [← hGe, min_self]
        have hne : G ≠ 0 := hG.ne'
        field_simp
      rw [e] at h2
      have hE : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
      have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hlt := mul_lt_mul_of_pos_left hE (Real.exp_pos (-1))
      rw [hprod] at hlt
      linarith
  obtain ⟨k1, k2⟩ := key
  unfold Hypothesis World.darkBranching
  rw [← hGe]
  constructor
  · rw [le_div_iff₀ hG]
    linarith
  · rw [div_lt_iff₀ hG]
    linarith

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun h => hw (reverse w h)⟩
