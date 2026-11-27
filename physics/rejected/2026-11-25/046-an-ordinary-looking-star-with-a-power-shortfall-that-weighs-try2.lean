-- @@ Hyp
/-- Euclidean distance of two points given by coordinates. -/
def sep (x y : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, (x i - y i) ^ 2)

/-- A finite population of stars and a finite population of black holes of any origin. -/
structure StellarData : Type where
  /-- gravitational constant -/
  G : ℝ
  /-- speed of light -/
  c : ℝ
  /-- opacity per unit mass of stellar gas -/
  kappa : ℝ
  nS : ℕ
  nH : ℕ
  /-- end of the early epoch, before any star begins to form -/
  tEarly : ℝ
  /-- onset of collapse of the cloud forming the star -/
  onset : Fin nS → ℝ
  birth : Fin nS → ℝ
  /-- end of the stellar phase -/
  stop : Fin nS → ℝ
  /-- centre of the star, or of the forming cloud before birth -/
  centre : Fin nS → ℝ → Fin 3 → ℝ
  /-- total mass, including holes in the core -/
  M : Fin nS → ℝ → ℝ
  R : Fin nS → ℝ → ℝ
  coreR : Fin nS → ℝ → ℝ
  /-- surface luminosity -/
  L : Fin nS → ℝ → ℝ
  /-- nuclear power -/
  Lnuc : Fin nS → ℝ → ℝ
  /-- power released from the thermal and gravitational reservoir -/
  Lgrav : Fin nS → ℝ → ℝ
  /-- remaining nuclear energy -/
  fuel : Fin nS → ℝ → ℝ
  /-- thermal plus gravitational energy -/
  therm : Fin nS → ℝ → ℝ
  /-- formation time of a hole -/
  formed : Fin nH → ℝ
  pos : Fin nH → ℝ → Fin 3 → ℝ
  /-- mass of a hole -/
  m : Fin nH → ℝ → ℝ
  /-- rest mass falling onto a hole per unit time -/
  acc : Fin nH → ℝ → ℝ
  /-- radiative efficiency of accretion -/
  eff : Fin nH → ℝ → ℝ
  /-- main sequence mass-radius relation -/
  Rms : ℝ → ℝ
  /-- main sequence mass-luminosity relation -/
  Lms : ℝ → ℝ
  /-- relative observational scatter about the main sequence -/
  tol : ℝ

namespace StellarData

/-- The hole exists and its horizon lies within the core of the star. -/
def InCore (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) (t : ℝ) : Prop :=
  D.formed b ≤ t ∧
    sep (D.pos b t) (D.centre s t) + 2 * D.G * D.m b t / D.c ^ 2 < D.coreR s t

/-- Power radiated by accretion onto a hole. -/
def Lacc (D : StellarData) (b : Fin D.nH) (t : ℝ) : ℝ :=
  D.eff b t * D.acc b t * D.c ^ 2

/-- Formed in the early universe, before any star. -/
def Primordial (D : StellarData) (b : Fin D.nH) : Prop := D.formed b ≤ D.tEarly

/-- The hole is outside the core when collapse begins, has entered it by the birth of the
star, and stays there for the whole stellar phase. -/
def CapturedAtBirth (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) : Prop :=
  ¬ D.InCore s b (D.onset s) ∧
    ∃ tc : ℝ, tc ∈ Set.Icc (D.onset s) (D.birth s) ∧
      ∀ t ∈ Set.Icc tc (D.stop s), D.InCore s b t

/-- Surface observables agree with those of a main sequence star of the same mass. -/
def OrdinaryLooking (D : StellarData) (s : Fin D.nS) (t : ℝ) : Prop :=
  |D.R s t - D.Rms (D.M s t)| ≤ D.tol * D.Rms (D.M s t) ∧
    |D.L s t - D.Lms (D.M s t)| ≤ D.tol * D.Lms (D.M s t)

end StellarData

/-- Physical modelling assumptions. Nothing here says that any star contains a hole. -/
structure World : Type where
  D : StellarData
  G_pos : 0 < D.G
  c_pos : 0 < D.c
  kappa_pos : 0 < D.kappa
  early : ∀ s, D.tEarly < D.onset s
  onset_birth : ∀ s, D.onset s < D.birth s
  birth_stop : ∀ s, D.birth s < D.stop s
  core_pos : ∀ s t, t ∈ Set.Icc (D.birth s) (D.stop s) → 0 < D.coreR s t
  core_lt : ∀ s t, t ∈ Set.Icc (D.birth s) (D.stop s) → D.coreR s t < D.R s t
  M_pos : ∀ s t, t ∈ Set.Icc (D.birth s) (D.stop s) → 0 < D.M s t
  L_pos : ∀ s t, t ∈ Set.Icc (D.birth s) (D.stop s) → 0 < D.L s t
  /-- stars only lose mass after birth -/
  M_anti : ∀ s, AntitoneOn (D.M s) (Set.Icc (D.birth s) (D.stop s))
  Lnuc_nonneg : ∀ s t, t ∈ Set.Icc (D.birth s) (D.stop s) → 0 ≤ D.Lnuc s t
  fuel_nonneg : ∀ s t, t ∈ Set.Icc (D.birth s) (D.stop s) → 0 ≤ D.fuel s t
  /-- nuclear burning uses up the fuel -/
  fuel_deriv : ∀ s t, t ∈ Set.Ioo (D.birth s) (D.stop s) →
    HasDerivAt (D.fuel s) (-(D.Lnuc s t)) t
  therm_deriv : ∀ s t, t ∈ Set.Ioo (D.birth s) (D.stop s) →
    HasDerivAt (D.therm s) (-(D.Lgrav s t)) t
  m_pos : ∀ b t, D.formed b ≤ t → 0 < D.m b t
  acc_nonneg : ∀ b t, 0 ≤ D.acc b t
  eff_nonneg : ∀ b t, 0 ≤ D.eff b t
  eff_lt : ∀ b t, D.eff b t < 1
  /-- a hole grows by the accreted mass which is not radiated -/
  growth : ∀ b t, D.formed b < t →
    HasDerivAt (D.m b) ((1 - D.eff b t) * D.acc b t) t
  /-- a hole in a core is less massive than the whole star -/
  m_lt : ∀ s b t, t ∈ Set.Icc (D.birth s) (D.stop s) → D.InCore s b t →
    D.m b t < D.M s t
  /-- accretion inside a star respects the Eddington limit -/
  eddington : ∀ s b t, t ∈ Set.Icc (D.birth s) (D.stop s) → D.InCore s b t →
    D.Lacc b t ≤ 4 * Real.pi * D.G * D.c * D.m b t / D.kappa
  /-- energy balance: the luminosity is the total of all power sources in the star -/
  energy : ∀ s t, t ∈ Set.Icc (D.birth s) (D.stop s) →
    D.L s t = D.Lnuc s t + D.Lgrav s t +
      ∑ b, Set.indicator {b | D.InCore s b t} (fun b => D.Lacc b t) b
  Rms_pos : ∀ x, 0 < D.Rms x
  Lms_pos : ∀ x, 0 < D.Lms x
  tol_pos : 0 < D.tol
  tol_lt : D.tol < 1

/-- Some star captured a primordial black hole at its birth, and at some time in its life
looks ordinary while part of its luminosity comes from accretion onto that hole. -/
def Hypothesis (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH),
    w.D.Primordial b ∧ w.D.CapturedAtBirth s b ∧
      ∃ t : ℝ, t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
        w.D.OrdinaryLooking s t ∧ 0 < w.D.Lacc b t ∧ w.D.Lacc b t < w.D.L s t

/-- Toy data: one star and one hole with accretion strength `a`. -/
def demo (a : ℝ) : StellarData where
  G := 1
  c := 1
  kappa := 1
  nS := 1
  nH := 1
  tEarly := 2
  onset := fun _ => 3
  birth := fun _ => 4
  stop := fun _ => 5
  centre := fun _ _ _ => 0
  M := fun _ _ => 50
  R := fun _ _ => 200
  coreR := fun _ _ => 100
  L := fun _ _ => 1 + a
  Lnuc := fun _ _ => 1
  Lgrav := fun _ _ => 0
  fuel := fun _ t => 10 - t
  therm := fun _ _ => 0
  formed := fun _ => 1
  pos := fun _ t _ => if t ≤ 3 then 1000 else 0
  m := fun _ t => 1 + a * t
  acc := fun _ _ => 2 * a
  eff := fun _ _ => 1 / 2
  Rms := fun _ => 200
  Lms := fun _ => 2
  tol := 1 / 2

theorem demo_in (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (s : Fin (demo a).nS)
    (b : Fin (demo a).nH) (t : ℝ) (ht : 3 < t) (ht5 : t ≤ 5) :
    (demo a).InCore s b t := by
  have h : ¬ t ≤ 3 := not_le.mpr ht
  have hat : a * t ≤ 1 * 5 := mul_le_mul h1 ht5 (by linarith) (by norm_num)
  refine ⟨?_, ?_⟩
  · show (1 : ℝ) ≤ t
    linarith
  · show sep (fun _ => if t ≤ 3 then (1000 : ℝ) else 0) (fun _ => (0 : ℝ))
      + 2 * 1 * (1 + a * t) / 1 ^ 2 < (100 : ℝ)
    have hz : sep (fun _ => if t ≤ 3 then (1000 : ℝ) else 0) (fun _ => (0 : ℝ)) = 0 := by
      simp [sep, h]
    have e : 2 * 1 * (1 + a * t) / 1 ^ 2 = 2 * (1 + a * t) := by ring
    rw [hz, e]
    linarith

theorem demo_Lacc (a : ℝ) (b : Fin (demo a).nH) (t : ℝ) : (demo a).Lacc b t = a := by
  show 1 / 2 * (2 * a) * 1 ^ 2 = a
  ring

theorem ind_sum {n : ℕ} (S : Set (Fin n)) (f : Fin n → ℝ) (x : ℝ)
    (h1 : ∀ b, b ∈ S) (h2 : ∀ b, f b = x) :
    ∑ b, Set.indicator S f b = (n : ℝ) * x := by
  have h : ∀ b, Set.indicator S f b = x := fun b =>
    (Set.indicator_of_mem (h1 b) f).trans (h2 b)
  simp [h]

theorem demo_energy (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (s : Fin (demo a).nS) (t : ℝ)
    (ht : 4 ≤ t) (ht5 : t ≤ 5) :
    (demo a).L s t = (demo a).Lnuc s t + (demo a).Lgrav s t +
      ∑ b, Set.indicator {b | (demo a).InCore s b t} (fun b => (demo a).Lacc b t) b := by
  have h := ind_sum {b | (demo a).InCore s b t} (fun b => (demo a).Lacc b t) a
    (fun b => demo_in a h0 h1 s b t (by linarith) ht5) (fun b => demo_Lacc a b t)
  have hn : ((demo a).nH : ℝ) = 1 := by
    show ((1 : ℕ) : ℝ) = 1
    exact Nat.cast_one
  rw [hn] at h
  rw [h]
  show (1 + a : ℝ) = 1 + 0 + 1 * a
  ring

theorem demo_growth (a t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + a * x) ((1 - 1 / 2) * (2 * a)) t := by
  have h : HasDerivAt (fun x : ℝ => 1 + a * x) (a * 1) t :=
    ((hasDerivAt_id' t).const_mul a).const_add 1
  have e : (1 - 1 / 2) * (2 * a) = a * 1 := by ring
  rw [e]
  exact h

theorem demo_edd (a t : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (ht : 1 ≤ t) :
    a ≤ 4 * Real.pi * 1 * 1 * (1 + a * t) / 1 := by
  have hp := Real.pi_gt_three
  have h2 : 0 ≤ Real.pi * (a * t) :=
    mul_nonneg (by linarith) (mul_nonneg h0 (by linarith))
  have e : 4 * Real.pi * 1 * 1 * (1 + a * t) / 1
      = 4 * Real.pi + 4 * (Real.pi * (a * t)) := by ring
  rw [e]
  linarith

def demoW (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : World where
  D := demo a
  G_pos := by
    show (0 : ℝ) < 1
    norm_num
  c_pos := by
    show (0 : ℝ) < 1
    norm_num
  kappa_pos := by
    show (0 : ℝ) < 1
    norm_num
  early := by
    intro s
    show (2 : ℝ) < 3
    norm_num
  onset_birth := by
    intro s
    show (3 : ℝ) < 4
    norm_num
  birth_stop := by
    intro s
    show (4 : ℝ) < 5
    norm_num
  core_pos := by
    intro s t _
    show (0 : ℝ) < 100
    norm_num
  core_lt := by
    intro s t _
    show (100 : ℝ) < 200
    norm_num
  M_pos := by
    intro s t _
    show (0 : ℝ) < 50
    norm_num
  L_pos := by
    intro s t _
    show (0 : ℝ) < 1 + a
    linarith
  M_anti := by
    intro s x _ y _ _
    show (50 : ℝ) ≤ 50
    exact le_refl _
  Lnuc_nonneg := by
    intro s t _
    show (0 : ℝ) ≤ 1
    norm_num
  fuel_nonneg := by
    intro s t ht
    have h5 : t ≤ 5 := ht.2
    show (0 : ℝ) ≤ 10 - t
    linarith
  fuel_deriv := by
    intro s t _
    show HasDerivAt (fun x : ℝ => 10 - x) (-(1 : ℝ)) t
    exact (hasDerivAt_id' t).const_sub 10
  therm_deriv := by
    intro s t _
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(0 : ℝ)) t
    rw [neg_zero]
    exact hasDerivAt_const t (0 : ℝ)
  m_pos := by
    intro b t ht
    have ht1 : (1 : ℝ) ≤ t := ht
    have h2 : 0 ≤ a * t := mul_nonneg h0 (by linarith)
    show (0 : ℝ) < 1 + a * t
    linarith
  acc_nonneg := by
    intro b t
    show (0 : ℝ) ≤ 2 * a
    linarith
  eff_nonneg := by
    intro b t
    show (0 : ℝ) ≤ 1 / 2
    norm_num
  eff_lt := by
    intro b t
    show (1 / 2 : ℝ) < 1
    norm_num
  growth := by
    intro b t _
    exact demo_growth a t
  m_lt := by
    intro s b t ht _
    have h4 : 4 ≤ t := ht.1
    have h5 : t ≤ 5 := ht.2
    have hat : a * t ≤ 1 * 5 := mul_le_mul h1 h5 (by linarith) (by norm_num)
    show 1 + a * t < (50 : ℝ)
    linarith
  eddington := by
    intro s b t ht _
    have h4 : 4 ≤ t := ht.1
    exact (le_of_eq (demo_Lacc a b t)).trans (demo_edd a t h0 h1 (by linarith))
  energy := by
    intro s t ht
    exact demo_energy a h0 h1 s t ht.1 ht.2
  Rms_pos := by
    intro x
    show (0 : ℝ) < 200
    norm_num
  Lms_pos := by
    intro x
    show (0 : ℝ) < 2
    norm_num
  tol_pos := by
    show (0 : ℝ) < 1 / 2
    norm_num
  tol_lt := by
    show (1 / 2 : ℝ) < 1
    norm_num

theorem demo_out (s : Fin (demo 1).nS) (b : Fin (demo 1).nH) :
    ¬ (demo 1).InCore s b 3 := by
  intro h
  obtain ⟨_, h2⟩ := h
  have h3 : sep (fun _ => if (3 : ℝ) ≤ 3 then (1000 : ℝ) else 0) (fun _ => (0 : ℝ))
      + 2 * 1 * (1 + 1 * 3) / 1 ^ 2 < (100 : ℝ) := h2
  rw [if_pos (le_refl (3 : ℝ))] at h3
  have h4 : (1000 : ℝ) ≤ sep (fun _ => (1000 : ℝ)) (fun _ => (0 : ℝ)) := by
    unfold sep
    rw [Real.le_sqrt' (by norm_num), Fin.sum_univ_three]
    norm_num
  have e : (2 * 1 * (1 + 1 * 3) / 1 ^ 2 : ℝ) = 8 := by norm_num
  rw [e] at h3
  linarith

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨demoW 1 (by norm_num) (by norm_num), (0 : Fin 1), (0 : Fin 1),
    ?_, ⟨?_, (4 : ℝ), ⟨?_, ?_⟩, ?_⟩, (4 : ℝ), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · show (1 : ℝ) ≤ 2
    norm_num
  · exact demo_out (0 : Fin 1) (0 : Fin 1)
  · show (3 : ℝ) ≤ 4
    norm_num
  · show (4 : ℝ) ≤ 4
    exact le_refl _
  · intro t ht
    have h4 : 4 ≤ t := ht.1
    have h5 : t ≤ 5 := ht.2
    exact demo_in 1 (by norm_num) (by norm_num) (0 : Fin 1) (0 : Fin 1) t
      (by linarith) h5
  · show (4 : ℝ) ≤ 4
    exact le_refl _
  · show (4 : ℝ) ≤ 5
    norm_num
  · show |(200 : ℝ) - 200| ≤ 1 / 2 * 200
    norm_num
  · show |(1 + 1 : ℝ) - 2| ≤ 1 / 2 * 2
    norm_num
  · show (0 : ℝ) < 1 / 2 * (2 * 1) * 1 ^ 2
    norm_num
  · show (1 / 2 * (2 * 1) * 1 ^ 2 : ℝ) < 1 + 1
    norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨demoW 0 (le_refl _) (by norm_num), ?_⟩
  rintro ⟨s, b, _, _, t, _, _, h, _⟩
  have h' : (0 : ℝ) < 1 / 2 * (2 * 0) * 1 ^ 2 := h
  norm_num at h'

-- @@ Stmt
/-- Sum of a quantity over the holes lying in the core of the star at time t. -/
def coreSum (D : StellarData) (s : Fin D.nS) (t : ℝ) (f : Fin D.nH → ℝ) : ℝ :=
  ∑ b, Set.indicator {b | D.InCore s b t} f b

/-- Number of holes in the core. -/
def coreCount (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  coreSum D s t (fun _ => 1)

/-- Luminosity supplied neither by nuclear burning nor by the thermal and
gravitational reservoir. -/
def shortfall (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  D.L s t - D.Lnuc s t - D.Lgrav s t

/-- Horizon radius of a hole. -/
def horizon (D : StellarData) (b : Fin D.nH) (t : ℝ) : ℝ :=
  2 * D.G * D.m b t / D.c ^ 2

/-- Depth of the hole below the core boundary. -/
def depth (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) (t : ℝ) : ℝ :=
  D.coreR s t - sep (D.pos b t) (D.centre s t)

def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    0 < shortfall w.D s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < (1 + w.D.tol) * w.D.Lms (w.D.M s t) ∧
    w.D.kappa * shortfall w.D s t
      ≤ 4 * Real.pi * w.D.G * w.D.c * coreSum w.D s t (fun b' => w.D.m b' t) ∧
    w.D.kappa * shortfall w.D s t
      < 2 * Real.pi * w.D.c ^ 3 * w.D.coreR s t * coreCount w.D s t ∧
    w.D.kappa * shortfall w.D s t
      < 2 * Real.pi * w.D.c ^ 3 * ((1 + w.D.tol) * w.D.Rms (w.D.M s t))
        * coreCount w.D s t ∧
    (∀ s', w.D.formed b < w.D.onset s') ∧
    (∀ x ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      0 ≤ horizon w.D b x - horizon w.D b (w.D.onset s) ∧
      horizon w.D b x - horizon w.D b (w.D.onset s)
        < depth w.D s b x - depth w.D s b (w.D.onset s)) ∧
    (∀ x ∈ Set.Icc t (w.D.stop s),
      0 < horizon w.D b x - horizon w.D b (w.D.onset s))

-- @@ Proof
theorem coreSum_le (D : StellarData) (s : Fin D.nS) (t : ℝ) (f g : Fin D.nH → ℝ)
    (h : ∀ b, D.InCore s b t → f b ≤ g b) : coreSum D s t f ≤ coreSum D s t g := by
  unfold coreSum
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : D.InCore s b t
  · have hm : b ∈ {b | D.InCore s b t} := hb
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    exact h b hb
  · simp [Set.indicator, hb]

theorem coreSum_lt (D : StellarData) (s : Fin D.nS) (t : ℝ) (f g : Fin D.nH → ℝ)
    (h : ∀ b, D.InCore s b t → f b < g b) (b0 : Fin D.nH) (h0 : D.InCore s b0 t) :
    coreSum D s t f < coreSum D s t g := by
  unfold coreSum
  apply Finset.sum_lt_sum
  · intro b _
    by_cases hb : D.InCore s b t
    · have hm : b ∈ {b | D.InCore s b t} := hb
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      exact (h b hb).le
    · simp [Set.indicator, hb]
  · refine ⟨b0, Finset.mem_univ b0, ?_⟩
    have hm : b0 ∈ {b | D.InCore s b t} := h0
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    exact h b0 h0

theorem coreSum_mul (D : StellarData) (s : Fin D.nS) (t a : ℝ) (f : Fin D.nH → ℝ) :
    coreSum D s t (fun b => a * f b) = a * coreSum D s t f := by
  unfold coreSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : D.InCore s b t
  · have hm : b ∈ {b | D.InCore s b t} := hb
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
  · simp [Set.indicator, hb]

theorem Lacc_nonneg (w : World) (b : Fin w.D.nH) (t : ℝ) : 0 ≤ w.D.Lacc b t :=
  mul_nonneg (mul_nonneg (w.eff_nonneg b t) (w.acc_nonneg b t)) (sq_nonneg w.D.c)

theorem shortfall_eq (w : World) (s : Fin w.D.nS) (t : ℝ)
    (ht : t ∈ Set.Icc (w.D.birth s) (w.D.stop s)) :
    shortfall w.D s t = coreSum w.D s t (fun b => w.D.Lacc b t) := by
  have h : w.D.L s t = w.D.Lnuc s t + w.D.Lgrav s t
      + coreSum w.D s t (fun b => w.D.Lacc b t) := w.energy s t ht
  unfold shortfall
  linarith

theorem shortfall_ge (w : World) (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ)
    (ht : t ∈ Set.Icc (w.D.birth s) (w.D.stop s)) (hb : w.D.InCore s b t) :
    w.D.Lacc b t ≤ shortfall w.D s t := by
  rw [shortfall_eq w s t ht]
  unfold coreSum
  have hm : b ∈ {b | w.D.InCore s b t} := hb
  have h := Finset.single_le_sum
    (f := fun b' => Set.indicator {b | w.D.InCore s b t} (fun b => w.D.Lacc b t) b')
    (s := Finset.univ)
    (fun i _ => Set.indicator_nonneg (fun a _ => Lacc_nonneg w a t) i)
    (Finset.mem_univ b)
  have e : Set.indicator {b | w.D.InCore s b t} (fun b => w.D.Lacc b t) b
      = w.D.Lacc b t := Set.indicator_of_mem hm _
  exact (le_of_eq e.symm).trans h

theorem edd_mul (w : World) (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ)
    (ht : t ∈ Set.Icc (w.D.birth s) (w.D.stop s)) (hb : w.D.InCore s b t) :
    w.D.kappa * w.D.Lacc b t ≤ 4 * Real.pi * w.D.G * w.D.c * w.D.m b t := by
  have h := (le_div_iff₀ w.kappa_pos).mp (w.eddington s b t ht hb)
  linarith [mul_comm w.D.kappa (w.D.Lacc b t)]

theorem weigh (w : World) (s : Fin w.D.nS) (t : ℝ)
    (ht : t ∈ Set.Icc (w.D.birth s) (w.D.stop s)) :
    w.D.kappa * shortfall w.D s t
      ≤ 4 * Real.pi * w.D.G * w.D.c * coreSum w.D s t (fun b' => w.D.m b' t) := by
  rw [shortfall_eq w s t ht, ← coreSum_mul, ← coreSum_mul]
  exact coreSum_le w.D s t _ _ (fun b hb => edd_mul w s b t ht hb)

theorem horizon_lt_depth (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) (t : ℝ)
    (hb : D.InCore s b t) : horizon D b t < depth D s b t := by
  have h := hb.2
  unfold horizon depth
  linarith

theorem horizon_lt_core (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) (t : ℝ)
    (hb : D.InCore s b t) : horizon D b t < D.coreR s t := by
  have h := horizon_lt_depth D s b t hb
  have h0 : 0 ≤ sep (D.pos b t) (D.centre s t) := Real.sqrt_nonneg _
  unfold depth at h
  linarith

theorem size_bound (w : World) (s : Fin w.D.nS) (b : Fin w.D.nH) (t r : ℝ)
    (ht : t ∈ Set.Icc (w.D.birth s) (w.D.stop s)) (hb : w.D.InCore s b t)
    (hr : w.D.coreR s t ≤ r) :
    w.D.kappa * shortfall w.D s t
      < 2 * Real.pi * w.D.c ^ 3 * r * coreCount w.D s t := by
  unfold coreCount
  rw [shortfall_eq w s t ht, ← coreSum_mul, ← coreSum_mul]
  refine coreSum_lt w.D s t _ _ ?_ b hb
  intro b' hb'
  have h1 := edd_mul w s b' t ht hb'
  have h2 : horizon w.D b' t < r :=
    lt_of_lt_of_le (horizon_lt_core w.D s b' t hb') hr
  have hc2 : w.D.c ^ 2 ≠ 0 := (pow_pos w.c_pos 2).ne'
  have h3 : horizon w.D b' t * w.D.c ^ 2 = 2 * w.D.G * w.D.m b' t := by
    unfold horizon
    exact div_mul_cancel₀ _ hc2
  have h4 : 2 * Real.pi * w.D.c ^ 3 * horizon w.D b' t
      = 4 * Real.pi * w.D.G * w.D.c * w.D.m b' t := by
    calc 2 * Real.pi * w.D.c ^ 3 * horizon w.D b' t
        = 2 * Real.pi * w.D.c * (horizon w.D b' t * w.D.c ^ 2) := by ring
      _ = 2 * Real.pi * w.D.c * (2 * w.D.G * w.D.m b' t) := by rw [h3]
      _ = 4 * Real.pi * w.D.G * w.D.c * w.D.m b' t := by ring
  have hk : 0 < 2 * Real.pi * w.D.c ^ 3 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos w.c_pos 3)
  have h5 : 2 * Real.pi * w.D.c ^ 3 * horizon w.D b' t
      < 2 * Real.pi * w.D.c ^ 3 * r := mul_lt_mul_of_pos_left h2 hk
  show w.D.kappa * w.D.Lacc b' t < 2 * Real.pi * w.D.c ^ 3 * r * 1
  rw [mul_one]
  linarith

theorem mass_mono (w : World) (b : Fin w.D.nH) :
    MonotoneOn (w.D.m b) (Set.Ioi (w.D.formed b)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro x hx
    exact (w.growth b x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioi (w.D.formed b) := interior_subset hx
    exact (w.growth b x hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioi (w.D.formed b) := interior_subset hx
    rw [(w.growth b x hx').deriv]
    exact mul_nonneg (by linarith [w.eff_lt b x]) (w.acc_nonneg b x)

theorem mass_strict (w : World) (b : Fin w.D.nH) (u t : ℝ)
    (hu : w.D.formed b < u) (hut : u < t) (hL : 0 < w.D.Lacc b t) :
    w.D.m b u < w.D.m b t := by
  by_contra hcon
  have hle : w.D.m b t ≤ w.D.m b u := not_lt.mp hcon
  have hft : w.D.formed b < t := hu.trans hut
  have hacc : 0 < w.D.acc b t := by
    rcases (w.acc_nonneg b t).lt_or_eq with h | h
    · exact h
    · exfalso
      unfold StellarData.Lacc at hL
      rw [← h] at hL
      simp at hL
  have hd : 0 < (1 - w.D.eff b t) * w.D.acc b t :=
    mul_pos (by linarith [w.eff_lt b t]) hacc
  have hmem : t ∈ Set.Icc u t := ⟨hut.le, le_refl t⟩
  have hU : UniqueDiffWithinAt ℝ (Set.Icc u t) t := uniqueDiffOn_Icc hut t hmem
  have h1 : HasDerivWithinAt (w.D.m b) ((1 - w.D.eff b t) * w.D.acc b t)
      (Set.Icc u t) t := (w.growth b t hft).hasDerivWithinAt
  have hconst : ∀ y ∈ Set.Icc u t, w.D.m b y = w.D.m b t := by
    intro y hy
    have hfy : w.D.formed b < y := lt_of_lt_of_le hu hy.1
    have a1 : w.D.m b u ≤ w.D.m b y := mass_mono w b hu hfy hy.1
    have a2 : w.D.m b y ≤ w.D.m b t := mass_mono w b hfy hft hy.2
    linarith
  have h2 : HasDerivWithinAt (w.D.m b) 0 (Set.Icc u t) t :=
    (hasDerivWithinAt_const t (Set.Icc u t) (w.D.m b t)).congr hconst rfl
  have e : (1 - w.D.eff b t) * w.D.acc b t = 0 :=
    (h1.derivWithin hU).symm.trans (h2.derivWithin hU)
  linarith

theorem horizon_eq (D : StellarData) (b : Fin D.nH) (t : ℝ) :
    horizon D b t = 2 * D.G / D.c ^ 2 * D.m b t := by
  unfold horizon
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨s, b, hprim, ⟨hout, tc, htc, hin⟩, t, ht, hord, hL, _⟩ := hw
  have hform : ∀ s', w.D.formed b < w.D.onset s' := fun s' =>
    lt_of_le_of_lt hprim (w.early s')
  have hcore : ∀ x ∈ Set.Icc (w.D.birth s) (w.D.stop s), w.D.InCore s b x :=
    fun x hx => hin x ⟨htc.2.trans hx.1, hx.2⟩
  have hbt := hcore t ht
  have hk : 0 < 2 * w.D.G / w.D.c ^ 2 :=
    div_pos (mul_pos (by norm_num) w.G_pos) (pow_pos w.c_pos 2)
  have hpos : 0 < shortfall w.D s t := lt_of_lt_of_le hL (shortfall_ge w s b t ht hbt)
  have hdo : depth w.D s b (w.D.onset s) ≤ horizon w.D b (w.D.onset s) := by
    by_contra hcon
    have hlt := not_le.mp hcon
    apply hout
    refine ⟨(hform s).le, ?_⟩
    unfold horizon depth at hlt
    linarith
  refine ⟨s, b, t, ht, hord, hpos, ?_, weigh w s t ht,
    size_bound w s b t _ ht hbt (le_refl _),
    size_bound w s b t _ ht hbt ?_, hform, ?_, ?_⟩
  · have h1 := (abs_le.mp hord.2).2
    have h2 : w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t := by
      unfold shortfall at hpos
      linarith
    have e : (1 + w.D.tol) * w.D.Lms (w.D.M s t)
        = w.D.Lms (w.D.M s t) + w.D.tol * w.D.Lms (w.D.M s t) := by ring
    rw [e]
    linarith
  · have h1 := (abs_le.mp hord.1).2
    have h2 := w.core_lt s t ht
    have e : (1 + w.D.tol) * w.D.Rms (w.D.M s t)
        = w.D.Rms (w.D.M s t) + w.D.tol * w.D.Rms (w.D.M s t) := by ring
    rw [e]
    linarith
  · intro x hx
    have hox : w.D.onset s ≤ x := (w.onset_birth s).le.trans hx.1
    have hfx : w.D.formed b < x := lt_of_lt_of_le (hform s) hox
    have hm : w.D.m b (w.D.onset s) ≤ w.D.m b x :=
      mass_mono w b (hform s) hfx hox
    have hh := mul_le_mul_of_nonneg_left hm hk.le
    rw [← horizon_eq, ← horizon_eq] at hh
    have hd := horizon_lt_depth w.D s b x (hcore x hx)
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    have hot : w.D.onset s < t := lt_of_lt_of_le (w.onset_birth s) ht.1
    have hft : w.D.formed b < t := (hform s).trans hot
    have hfx : w.D.formed b < x := lt_of_lt_of_le hft hx.1
    have h1 := mass_strict w b (w.D.onset s) t (hform s) hot hL
    have h2 : w.D.m b t ≤ w.D.m b x := mass_mono w b hft hfx hx.1
    have hh := mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) hk
    rw [← horizon_eq, ← horizon_eq] at hh
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨demoW 0 (le_refl _) (by norm_num), ?_⟩
  rintro ⟨s, b, t, _, _, h, _⟩
  have h' : (0 : ℝ) < 1 + 0 - 1 - 0 := h
  norm_num at h'
