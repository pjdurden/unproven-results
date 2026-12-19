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
/-- Some black hole's depth below some star's core boundary (core radius minus the hole's
distance from the centre) is strictly larger at the birth of the star than at the onset of
collapse of its parent cloud. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH),
    w.D.coreR s (w.D.onset s) - sep (w.D.pos b (w.D.onset s)) (w.D.centre s (w.D.onset s)) <
      w.D.coreR s (w.D.birth s) - sep (w.D.pos b (w.D.birth s)) (w.D.centre s (w.D.birth s))

-- @@ Proof
theorem hole_mono (w : World) (b : Fin w.D.nH) :
    MonotoneOn (w.D.m b) (Set.Ioi (w.D.formed b)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro x hx
    exact (w.growth b x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    exact (w.growth b x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(w.growth b x hx).deriv]
    have h1 := w.eff_lt b x
    exact mul_nonneg (by linarith) (w.acc_nonneg b x)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨s, b, hP, hcap, -⟩ := h
  obtain ⟨hout, tc, htc, hin⟩ := hcap
  have hP' : w.D.formed b ≤ w.D.tEarly := hP
  have hfo : w.D.formed b < w.D.onset s := lt_of_le_of_lt hP' (w.early s)
  have hob := w.onset_birth s
  have hbs := w.birth_stop s
  have htc2 : tc ≤ w.D.birth s := htc.2
  have hinb : w.D.InCore s b (w.D.birth s) := hin _ ⟨htc2, hbs.le⟩
  obtain ⟨-, hB⟩ := hinb
  have hB' : sep (w.D.pos b (w.D.birth s)) (w.D.centre s (w.D.birth s))
      + 2 * w.D.G * w.D.m b (w.D.birth s) / w.D.c ^ 2 < w.D.coreR s (w.D.birth s) := hB
  have hO : w.D.coreR s (w.D.onset s) ≤
      sep (w.D.pos b (w.D.onset s)) (w.D.centre s (w.D.onset s))
        + 2 * w.D.G * w.D.m b (w.D.onset s) / w.D.c ^ 2 := by
    by_contra hc
    push_neg at hc
    exact hout (show w.D.InCore s b (w.D.onset s) from And.intro hfo.le hc)
  have hfb : w.D.formed b < w.D.birth s := by linarith
  have hm : w.D.m b (w.D.onset s) ≤ w.D.m b (w.D.birth s) :=
    hole_mono w b hfo hfb hob.le
  have hG := w.G_pos
  have hk : 0 < 2 * w.D.G / w.D.c ^ 2 := div_pos (by linarith) (pow_pos w.c_pos 2)
  have e1 : ∀ x : ℝ, 2 * w.D.G * x / w.D.c ^ 2 = (2 * w.D.G / w.D.c ^ 2) * x :=
    fun x => by ring
  have eo := e1 (w.D.m b (w.D.onset s))
  have eb := e1 (w.D.m b (w.D.birth s))
  have hmk := mul_le_mul_of_nonneg_left hm hk.le
  refine ⟨s, b, ?_⟩
  linarith

/-- A world with no stars and no holes. -/
def emptyD : StellarData where
  G := 1
  c := 1
  kappa := 1
  nS := 0
  nH := 0
  tEarly := 0
  onset := fun _ => 0
  birth := fun _ => 0
  stop := fun _ => 0
  centre := fun _ _ _ => 0
  M := fun _ _ => 0
  R := fun _ _ => 0
  coreR := fun _ _ => 0
  L := fun _ _ => 0
  Lnuc := fun _ _ => 0
  Lgrav := fun _ _ => 0
  fuel := fun _ _ => 0
  therm := fun _ _ => 0
  formed := fun _ => 0
  pos := fun _ _ _ => 0
  m := fun _ _ => 0
  acc := fun _ _ => 0
  eff := fun _ _ => 0
  Rms := fun _ => 1
  Lms := fun _ => 1
  tol := 1 / 2

def emptyW : World where
  D := emptyD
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
    exact (Nat.not_lt_zero _ s.isLt).elim
  onset_birth := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  birth_stop := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  core_pos := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  core_lt := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  M_pos := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  L_pos := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  M_anti := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  Lnuc_nonneg := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  fuel_nonneg := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  fuel_deriv := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  therm_deriv := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  m_pos := by
    intro b
    exact (Nat.not_lt_zero _ b.isLt).elim
  acc_nonneg := by
    intro b
    exact (Nat.not_lt_zero _ b.isLt).elim
  eff_nonneg := by
    intro b
    exact (Nat.not_lt_zero _ b.isLt).elim
  eff_lt := by
    intro b
    exact (Nat.not_lt_zero _ b.isLt).elim
  growth := by
    intro b
    exact (Nat.not_lt_zero _ b.isLt).elim
  m_lt := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  eddington := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  energy := by
    intro s
    exact (Nat.not_lt_zero _ s.isLt).elim
  Rms_pos := by
    intro x
    show (0 : ℝ) < 1
    norm_num
  Lms_pos := by
    intro x
    show (0 : ℝ) < 1
    norm_num
  tol_pos := by
    show (0 : ℝ) < 1 / 2
    norm_num
  tol_lt := by
    show (1 / 2 : ℝ) < 1
    norm_num

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨emptyW, ?_⟩
  rintro ⟨s, _, _⟩
  exact (Nat.not_lt_zero _ s.isLt).elim
