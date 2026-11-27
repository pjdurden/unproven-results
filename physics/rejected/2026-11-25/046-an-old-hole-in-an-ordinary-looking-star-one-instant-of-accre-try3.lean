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
/-- Rest mass per unit time that ends up in the hole. -/
def feed (D : StellarData) (b : Fin D.nH) (t : ℝ) : ℝ :=
  (1 - D.eff b t) * D.acc b t

/-- Times in a window at which the hole swallows mass faster than `ρ`. -/
def feedSet (D : StellarData) (b : Fin D.nH) (ρ u v : ℝ) : Set ℝ :=
  {x | x ∈ Set.Ioc u v ∧ ρ < feed D b x}

def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    (∀ s', w.D.formed b < w.D.onset s') ∧
    ¬ w.D.InCore s b (w.D.onset s) ∧
    (∀ x ∈ Set.Icc (w.D.birth s) (w.D.stop s), w.D.InCore s b x) ∧
    0 < feed w.D b t ∧
    (∀ ρ u v : ℝ, ρ < feed w.D b t → w.D.birth s ≤ u → u < v → v ≤ w.D.stop s →
      t ∈ Set.Icc u v → 0 < MeasureTheory.volume (feedSet w.D b ρ u v)) ∧
    (∀ ρ : ℝ, 0 < ρ →
      ρ * (MeasureTheory.volume
        (feedSet w.D b ρ (w.D.birth s) (w.D.stop s))).toReal
        < w.D.M s (w.D.stop s)) ∧
    (∀ u v : ℝ, w.D.birth s ≤ u → u < v → v ≤ w.D.stop s → t ∈ Set.Icc u v →
      0 < (∫ x in u..v, feed w.D b x) ∧
      (∫ x in u..v, feed w.D b x)
        ≤ (w.D.M s u - w.D.m b u) - (w.D.M s v - w.D.m b v)) ∧
    (∫ x in (w.D.birth s)..(w.D.stop s), feed w.D b x) < w.D.M s (w.D.stop s) ∧
    w.D.kappa * w.D.Lacc b t
      < 4 * Real.pi * w.D.G * w.D.c * w.D.M s (w.D.stop s)

-- @@ Proof
theorem ftc (f f' : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hd : ∀ x ∈ Set.Icc u v, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Set.Icc u v, 0 ≤ f' x) :
    IntervalIntegrable f' MeasureTheory.volume u v ∧
      (∫ x in u..v, f' x) = f v - f u := by
  have hu : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv
  have hmin : min u v = u := min_eq_left huv
  have hmax : max u v = v := max_eq_right huv
  have hc : ContinuousOn f (Set.uIcc u v) := by
    intro x hx
    rw [hu] at hx
    exact (hd x hx).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable f' MeasureTheory.volume u v := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hc
    · intro x hx
      rw [hmin, hmax] at hx
      exact hd x ⟨hx.1.le, hx.2.le⟩
    · intro x hx
      rw [hmin, hmax] at hx
      exact hn x ⟨hx.1.le, hx.2.le⟩
  refine ⟨hi, ?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [hu] at hx
    exact hd x hx
  · exact hi

theorem key (f : ℝ → ℝ) (c ρ t u v : ℝ) (hd : HasDerivAt f c t) (hρ : ρ < c)
    (hu : u ≤ t) (hv : t ≤ v) (huv : u < v) :
    ∃ x y : ℝ, u ≤ x ∧ x < y ∧ y ≤ v ∧ ρ * (y - x) < f y - f x := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hρ)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, H⟩ := h1
  rcases lt_or_ge t v with h | h
  · obtain ⟨δ, hδ, hd1, hd2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 2 ∧ δ ≤ v - t :=
      ⟨min (ε / 2) (v - t), lt_min (by linarith) (by linarith),
        min_le_left _ _, min_le_right _ _⟩
    refine ⟨t, t + δ, hu, by linarith, by linarith, ?_⟩
    have hdist : dist (t + δ) t < ε := by
      have e : t + δ - t = δ := by ring
      rw [Real.dist_eq, e, abs_of_pos hδ]
      linarith
    have hne : t + δ ∈ ({t}ᶜ : Set ℝ) := by
      intro he
      have he' : t + δ = t := he
      linarith
    have h2 := H hdist hne
    have hp : 0 < t + δ - t := by linarith
    rw [slope_def_field, lt_div_iff₀ hp] at h2
    exact h2
  · obtain ⟨δ, hδ, hd1, hd2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 2 ∧ δ ≤ t - u :=
      ⟨min (ε / 2) (t - u), lt_min (by linarith) (by linarith),
        min_le_left _ _, min_le_right _ _⟩
    refine ⟨t - δ, t, by linarith, by linarith, hv, ?_⟩
    have hdist : dist (t - δ) t < ε := by
      have e : t - δ - t = -δ := by ring
      rw [Real.dist_eq, e, abs_neg, abs_of_pos hδ]
      linarith
    have hne : t - δ ∈ ({t}ᶜ : Set ℝ) := by
      intro he
      have he' : t - δ = t := he
      linarith
    have h2 := H hdist hne
    have e2 : (f (t - δ) - f t) / (t - δ - t) = (f t - f (t - δ)) / δ := by
      have e3 : t - δ - t = -δ := by ring
      rw [e3, div_neg, ← neg_div, neg_sub]
    rw [slope_def_field, e2, lt_div_iff₀ hδ] at h2
    have e4 : t - (t - δ) = δ := by ring
    rw [e4]
    exact h2

theorem exceed (f f' : ℝ → ℝ) (ρ t u v : ℝ) (huv : u < v) (ht : t ∈ Set.Icc u v)
    (hd : ∀ x ∈ Set.Icc u v, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Set.Icc u v, 0 ≤ f' x) (hρ : ρ < f' t) :
    0 < MeasureTheory.volume {x : ℝ | x ∈ Set.Ioc u v ∧ ρ < f' x} := by
  refine pos_iff_ne_zero.mpr ?_
  intro h0
  obtain ⟨x, y, hx, hxy, hy, hlt⟩ := key f (f' t) ρ t u v (hd t ht) hρ ht.1 ht.2 huv
  obtain ⟨hi, he⟩ := ftc f f' x y hxy.le
    (fun z hz => hd z ⟨hx.trans hz.1, hz.2.trans hy⟩)
    (fun z hz => hn z ⟨hx.trans hz.1, hz.2.trans hy⟩)
  have hae : ∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Ioc x y)), f' z ≤ ρ := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null ?_ h0
    intro z hz
    have hz' : ¬ (z ∈ Set.Ioc x y → f' z ≤ ρ) := hz
    have h1 : z ∈ Set.Ioc x y := by
      by_contra h
      exact hz' (fun hh => absurd hh h)
    have h2 : ρ < f' z := by
      by_contra h
      exact hz' (fun _ => not_lt.mp h)
    exact ⟨⟨lt_of_le_of_lt hx h1.1, h1.2.trans hy⟩, h2⟩
  have hk : IntervalIntegrable (fun _ : ℝ => ρ) MeasureTheory.volume x y :=
    continuous_const.intervalIntegrable x y
  have hm : (∫ z in x..y, f' z) ≤ ∫ _z in x..y, ρ := by
    rw [intervalIntegral.integral_of_le hxy.le, intervalIntegral.integral_of_le hxy.le]
    exact MeasureTheory.integral_mono_ae hi.1 hk.1 hae
  rw [he, intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith

theorem cheb (f f' : ℝ → ℝ) (ρ u v : ℝ) (huv : u ≤ v) (hρ : 0 < ρ)
    (hd : ∀ x ∈ Set.Icc u v, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Set.Icc u v, 0 ≤ f' x) :
    ρ * (MeasureTheory.volume {x : ℝ | x ∈ Set.Ioc u v ∧ ρ < f' x}).toReal
      ≤ f v - f u := by
  obtain ⟨hi, he⟩ := ftc f f' u v huv hd hn
  have hnn : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc u v)), 0 ≤ f' x := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall (fun x hx => hn x ⟨hx.1.le, hx.2⟩)
  have h := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := MeasureTheory.volume.restrict (Set.Ioc u v)) (f := f') hnn hi.1 ρ
  have hle : (MeasureTheory.volume {x : ℝ | x ∈ Set.Ioc u v ∧ ρ < f' x}).toReal
      ≤ ((MeasureTheory.volume.restrict (Set.Ioc u v)) {x : ℝ | ρ ≤ f' x}).toReal := by
    refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
    rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc]
    refine MeasureTheory.measure_mono ?_
    intro x hx
    exact ⟨le_of_lt hx.2, hx.1⟩
  have h3 : (∫ x in Set.Ioc u v, f' x) = f v - f u := by
    rw [← intervalIntegral.integral_of_le huv]
    exact he
  calc ρ * (MeasureTheory.volume {x : ℝ | x ∈ Set.Ioc u v ∧ ρ < f' x}).toReal
      ≤ ρ * ((MeasureTheory.volume.restrict (Set.Ioc u v))
          {x : ℝ | ρ ≤ f' x}).toReal := mul_le_mul_of_nonneg_left hle hρ.le
    _ ≤ ∫ x in Set.Ioc u v, f' x := h
    _ = f v - f u := h3

theorem mono_of (f f' : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hd : ∀ x ∈ Set.Icc u v, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Set.Icc u v, 0 ≤ f' x) : f u ≤ f v := by
  have he := (ftc f f' u v huv hd hn).2
  have h0 : 0 ≤ ∫ x in u..v, f' x := intervalIntegral.integral_nonneg huv hn
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨s, b, hp, ⟨hout, tc, htc, hin⟩, t, ht, hord, hL, _⟩
  have hp' : w.D.formed b ≤ w.D.tEarly := hp
  have hbs : w.D.birth s < w.D.stop s := w.birth_stop s
  have hform : ∀ s', w.D.formed b < w.D.onset s' :=
    fun s' => lt_of_le_of_lt hp' (w.early s')
  have hfb : w.D.formed b < w.D.birth s := (hform s).trans (w.onset_birth s)
  have hcore : ∀ x ∈ Set.Icc (w.D.birth s) (w.D.stop s), w.D.InCore s b x :=
    fun x hx => hin x ⟨htc.2.trans hx.1, hx.2⟩
  have hstop : w.D.stop s ∈ Set.Icc (w.D.birth s) (w.D.stop s) :=
    ⟨hbs.le, le_refl _⟩
  have hms : w.D.m b (w.D.stop s) < w.D.M s (w.D.stop s) :=
    w.m_lt s b _ hstop (hcore _ hstop)
  have hmb : 0 < w.D.m b (w.D.birth s) := w.m_pos b _ hfb.le
  have hd : ∀ x ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      HasDerivAt (w.D.m b) (feed w.D b x) x :=
    fun x hx => w.growth b x (lt_of_lt_of_le hfb hx.1)
  have hn : ∀ x ∈ Set.Icc (w.D.birth s) (w.D.stop s), 0 ≤ feed w.D b x := by
    intro x _
    have h1 := w.eff_lt b x
    exact mul_nonneg (by linarith) (w.acc_nonneg b x)
  have hacc : 0 < w.D.acc b t := by
    refine lt_of_le_of_ne (w.acc_nonneg b t) ?_
    intro h
    have hL' : 0 < w.D.eff b t * w.D.acc b t * w.D.c ^ 2 := hL
    rw [← h, mul_zero, zero_mul] at hL'
    exact lt_irrefl _ hL'
  have hfeed : 0 < feed w.D b t := by
    have h1 := w.eff_lt b t
    exact mul_pos (by linarith) hacc
  have hmono : ∀ x y : ℝ, w.D.birth s ≤ x → x ≤ y → y ≤ w.D.stop s →
      w.D.m b x ≤ w.D.m b y := by
    intro x y hx hxy hy
    exact mono_of (w.D.m b) (feed w.D b) x y hxy
      (fun z hz => hd z ⟨hx.trans hz.1, hz.2.trans hy⟩)
      (fun z hz => hn z ⟨hx.trans hz.1, hz.2.trans hy⟩)
  have hint := (ftc (w.D.m b) (feed w.D b) _ _ hbs.le hd hn).2
  refine ⟨s, b, t, ht, hord, hform, hout, hcore, hfeed, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ u v hρ hu huv hv htw
    exact exceed (w.D.m b) (feed w.D b) ρ t u v huv htw
      (fun z hz => hd z ⟨hu.trans hz.1, hz.2.trans hv⟩)
      (fun z hz => hn z ⟨hu.trans hz.1, hz.2.trans hv⟩) hρ
  · intro ρ hρ
    have h := cheb (w.D.m b) (feed w.D b) ρ _ _ hbs.le hρ hd hn
    refine lt_of_le_of_lt h ?_
    linarith
  · intro u v hu huv hv htw
    have he := (ftc (w.D.m b) (feed w.D b) u v huv.le
      (fun z hz => hd z ⟨hu.trans hz.1, hz.2.trans hv⟩)
      (fun z hz => hn z ⟨hu.trans hz.1, hz.2.trans hv⟩)).2
    obtain ⟨x, y, hx, hxy, hy, hlt⟩ := key (w.D.m b) (feed w.D b t) 0 t u v
      (hd t ht) hfeed htw.1 htw.2 huv
    have h1 := hmono u x hu hx (hxy.le.trans (hy.trans hv))
    have h2 := hmono y v (hu.trans (hx.trans hxy.le)) hy hv
    have hM : w.D.M s v ≤ w.D.M s u :=
      w.M_anti s ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv.le
    rw [zero_mul] at hlt
    rw [he]
    constructor
    · linarith
    · linarith
  · rw [hint]
    linarith
  · have hE := w.eddington s b t ht (hcore t ht)
    rw [le_div_iff₀ w.kappa_pos] at hE
    have hm : w.D.m b t < w.D.M s (w.D.stop s) :=
      lt_of_le_of_lt (hmono t _ ht.1 ht.2 (le_refl _)) hms
    have hk : 0 < 4 * Real.pi * w.D.G * w.D.c :=
      mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) w.G_pos) w.c_pos
    have h3 := mul_lt_mul_of_pos_left hm hk
    rw [mul_comm w.D.kappa]
    exact lt_of_le_of_lt hE h3

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨demoW 0 (le_refl _) (by norm_num), ?_⟩
  rintro ⟨s, b, t, _, _, _, _, _, h, _⟩
  have h' : (0 : ℝ) < (1 - 1 / 2) * (2 * 0) := h
  norm_num at h'
