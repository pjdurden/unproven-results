-- @@ Hyp
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Inverse-square direction field `x / |x|^3`. -/
def pull (x : E3) : E3 := (‖x‖ ^ 3)⁻¹ • x

/-- Heliocentric positions and velocities of `k` unseen bodies and `n` distant small bodies. -/
structure History (k n : ℕ) : Type where
  bpos : Fin k → ℝ → E3
  bvel : Fin k → ℝ → E3
  tpos : Fin n → ℝ → E3
  tvel : Fin n → ℝ → E3

/-- Physical data of the Solar System. Any number of unseen bodies (also none) is allowed. -/
structure Setting : Type where
  /-- number of unseen massive bodies -/
  k : ℕ
  /-- number of observed distant small bodies, treated as test particles -/
  n : ℕ
  G : ℝ
  c : ℝ
  sunMass : ℝ
  earthMass : ℝ
  /-- heliocentric distance of Neptune -/
  neptune : ℝ
  /-- mean resultant length above which apsidal directions count as clustered -/
  kappa : ℝ
  mass : Fin k → ℝ
  /-- radius of the region holding the mass of the body -/
  radius : Fin k → ℝ
  /-- cosmic time at which the body collapsed to its present form -/
  formed : Fin k → ℝ
  /-- end of the radiation era -/
  radEnd : ℝ
  sunBirth : ℝ
  /-- start of the epoch over which the distant orbits are followed -/
  start : ℝ
  now : ℝ
  /-- heliocentric acceleration due to known planets, stars and the Galaxy -/
  known : ℝ → E3 → E3
  /-- places of the Sun and the known bodies -/
  occupied : ℝ → Set E3
  G_pos : 0 < G
  c_pos : 0 < c
  sun_pos : 0 < sunMass
  earth_pos : 0 < earthMass
  neptune_pos : 0 < neptune
  kappa_pos : 0 < kappa
  kappa_lt : kappa < 1
  mass_pos : ∀ j, 0 < mass j
  radius_pos : ∀ j, 0 < radius j
  rad_lt : radEnd < sunBirth
  birth_le : sunBirth ≤ start
  start_lt : start < now
  sun_mem : ∀ t, (0 : E3) ∈ occupied t
  /-- away from known bodies the known field is locally Lipschitz in position -/
  known_lip : ∀ t x, x ∉ occupied t → ∃ K : NNReal, ∃ U ∈ nhds x,
    ∀ᶠ s in nhds t, LipschitzOnWith K (known s) U

/-- Heliocentric acceleration of a test particle at `x` when the unseen bodies in `A` act
(direct and indirect terms). -/
def Setting.testAcc (S : Setting) (A : Finset (Fin S.k)) (h : History S.k S.n)
    (t : ℝ) (x : E3) : E3 :=
  -((S.G * S.sunMass) • pull x) + S.known t x +
    ∑ j ∈ A, (S.G * S.mass j) • (pull (h.bpos j t - x) - pull (h.bpos j t))

/-- The unseen bodies in `A` move by Newton's law, without collisions, on `[lo, hi]`. -/
def Setting.BodiesObey (S : Setting) (A : Finset (Fin S.k)) (h : History S.k S.n)
    (lo hi : ℝ) : Prop :=
  ∀ j ∈ A, ∀ t ∈ Set.Icc lo hi,
    h.bpos j t ∉ S.occupied t ∧ (∀ i ∈ A, i ≠ j → h.bpos i t ≠ h.bpos j t) ∧
    HasDerivAt (h.bpos j) (h.bvel j t) t ∧
    HasDerivAt (h.bvel j)
      (S.testAcc (A.erase j) h t (h.bpos j t) - (S.G * S.mass j) • pull (h.bpos j t)) t

/-- The distant small bodies move by Newton's law, without collisions, on `[lo, hi]`. -/
def Setting.TnosObey (S : Setting) (A : Finset (Fin S.k)) (h : History S.k S.n)
    (lo hi : ℝ) : Prop :=
  ∀ i, ∀ t ∈ Set.Icc lo hi,
    h.tpos i t ∉ S.occupied t ∧ (∀ j ∈ A, h.bpos j t ≠ h.tpos i t) ∧
    HasDerivAt (h.tpos i) (h.tvel i t) t ∧
    HasDerivAt (h.tvel i) (S.testAcc A h t (h.tpos i t)) t

/-- Osculating eccentricity vector, pointing to perihelion. -/
def eccVec (μ : ℝ) (x v : E3) : E3 :=
  (‖v‖ ^ 2 / μ - ‖x‖⁻¹) • x - (inner ℝ x v / μ) • v

/-- Specific orbital energy. -/
def energy (μ : ℝ) (x v : E3) : ℝ := ‖v‖ ^ 2 / 2 - μ / ‖x‖

/-- Unit vector toward perihelion (zero for a circular orbit). -/
def apsis (μ : ℝ) (x v : E3) : E3 := ‖eccVec μ x v‖⁻¹ • eccVec μ x v

/-- Mean resultant length of the perihelion directions of the distant small bodies. -/
def Setting.resultant (S : Setting) (h : History S.k S.n) (t : ℝ) : ℝ :=
  ‖((S.n : ℕ) : ℝ)⁻¹ • ∑ i : Fin S.n, apsis (S.G * S.sunMass) (h.tpos i t) (h.tvel i t)‖

/-- The distant orbits are apsidally clustered at present. -/
def Setting.Clustered (S : Setting) (h : History S.k S.n) : Prop :=
  S.kappa ≤ S.resultant h S.now

/-- A Solar System together with its actual history. -/
structure World : Type where
  S : Setting
  actual : History S.k S.n
  bodies_obey : S.BodiesObey Finset.univ actual S.sunBirth S.now
  tnos_obey : S.TnosObey Finset.univ actual S.start S.now
  tno_outer : ∀ i, ∀ t ∈ Set.Icc S.start S.now, S.neptune < ‖actual.tpos i t‖
  tno_bound : ∀ i, energy (S.G * S.sunMass) (actual.tpos i S.now) (actual.tvel i S.now) < 0

/-- `h` is the history that follows from the actual state at `start` when body `j` is deleted. -/
def Without (w : World) (j : Fin w.S.k) (h : History w.S.k w.S.n) : Prop :=
  w.S.BodiesObey (Finset.univ.erase j) h w.S.start w.S.now ∧
  w.S.TnosObey (Finset.univ.erase j) h w.S.start w.S.now ∧
  (∀ i, i ≠ j → h.bpos i w.S.start = w.actual.bpos i w.S.start ∧
    h.bvel i w.S.start = w.actual.bvel i w.S.start) ∧
  (∀ i, h.tpos i w.S.start = w.actual.tpos i w.S.start ∧
    h.tvel i w.S.start = w.actual.tvel i w.S.start)

/-- Body `j` shapes the outer orbits: they are clustered, and without `j` they would not be. -/
def Shapes (w : World) (j : Fin w.S.k) : Prop :=
  w.S.Clustered w.actual ∧ ∃ h, Without w j h ∧ ¬ w.S.Clustered h

/-- The body lies inside its own Schwarzschild radius. -/
def IsBlackHole (w : World) (j : Fin w.S.k) : Prop :=
  w.S.radius j ≤ 2 * w.S.G * w.S.mass j / w.S.c ^ 2

/-- The body formed in the radiation era. -/
def IsPrimordial (w : World) (j : Fin w.S.k) : Prop := w.S.formed j < w.S.radEnd

/-- Mass range of the proposal: half to twenty Earth masses. -/
def FewEarthMasses (w : World) (j : Fin w.S.k) : Prop :=
  w.S.earthMass / 2 ≤ w.S.mass j ∧ w.S.mass j ≤ 20 * w.S.earthMass

/-- The body was unbound from the Sun, then became bound and stayed bound beyond Neptune. -/
def Captured (w : World) (j : Fin w.S.k) : Prop :=
  ∃ s tc, w.S.sunBirth ≤ s ∧ s < tc ∧ tc ≤ w.S.now ∧
    0 < energy (w.S.G * (w.S.sunMass + w.S.mass j)) (w.actual.bpos j s) (w.actual.bvel j s) ∧
    ∀ t ∈ Set.Icc tc w.S.now,
      energy (w.S.G * (w.S.sunMass + w.S.mass j)) (w.actual.bpos j t) (w.actual.bvel j t) < 0 ∧
      w.S.neptune < ‖w.actual.bpos j t‖

/-- The body shaping the outer orbits is a captured primordial black hole of a few Earth masses. -/
def Hypothesis (w : World) : Prop :=
  ∃ j, Shapes w j ∧ (∀ i, Shapes w i → i = j) ∧ IsBlackHole w j ∧ IsPrimordial w j ∧
    FewEarthMasses w j ∧ Captured w j

/-! Witness -/

def vec (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]
@[simp] theorem vec_c0 (a b c : ℝ) : (vec a b c) 0 = a := rfl
@[simp] theorem vec_c1 (a b c : ℝ) : (vec a b c) 1 = b := rfl
@[simp] theorem vec_c2 (a b c : ℝ) : (vec a b c) 2 = c := rfl

theorem vext {u v : E3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  refine PiLp.ext (fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem nsq (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

theorem inn (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

def wE : E3 := vec 1 0 0
def wX : E3 := vec (3/5) (-(3/10)) 0
def wD : E3 := vec (66/265) (72/265) 0
def wK : E3 := vec (64/265) (48/265) 0
def wN : E3 := vec 12 (-11) 0
def wm : ℝ := 6/53
def wY (t : ℝ) : E3 := wX + (-(1/2) * (t * t)) • wD
def wM : ℝ := 36/265 * ‖wY 1‖
def ell (z : E3) : ℝ := inner ℝ wN z - 21/2
def wH (z : E3) : E3 := -wD + ell z • wK
def wq (n : ℕ) (t : ℝ) : ℝ := if t < 0 then t ^ n else 0
def wPos (t : ℝ) : E3 := wE + wq 4 t • wE
def wVel (t : ℝ) : E3 := (4 * wq 3 t) • wE
def wAcc (t : ℝ) : E3 := (4 * (3 * wq 2 t)) • wE
def wA (t : ℝ) : E3 := wAcc t + wm • pull (wPos t) - wH (wPos t)
def wKn (t : ℝ) (z : E3) : E3 := wM • pull z + wH z + wA t

theorem ell_eq (z : E3) : ell z = 12 * z 0 - 11 * z 1 - 21/2 := by
  unfold ell
  rw [inn]
  simp only [wN, vec_c0, vec_c1, vec_c2]
  ring

theorem ell_ne {z : E3} (h : ell z = 0) : z ≠ 0 := by
  intro e
  rw [e] at h
  unfold ell at h
  rw [inner_zero_right] at h
  norm_num at h

theorem ell_X : ell wX = 0 := by
  rw [ell_eq]; norm_num [wX]

theorem ell_E : ell wE = 3/2 := by
  rw [ell_eq]; norm_num [wE]

theorem ell_Y (t : ℝ) : ell (wY t) = 0 := by
  rw [ell_eq]
  simp only [wY, wX, wD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec_c0, vec_c1]
  ring

theorem wM_pos : 0 < wM := by
  have : 0 < ‖wY 1‖ := norm_pos_iff.mpr (ell_ne (ell_Y 1))
  unfold wM
  positivity

theorem wM_le : wM ≤ 1 := by
  have h : ‖wY 1‖ ^ 2 ≤ 1 := by
    rw [nsq]
    simp only [wY, wX, wD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec_c0, vec_c1, vec_c2]
    norm_num
  have h2 : ‖wY 1‖ ≤ 1 := by nlinarith [norm_nonneg (wY 1)]
  unfold wM
  linarith

theorem norm_E : ‖wE‖ = 1 := by
  have h : ‖wE‖ ^ 2 = 1 := by
    rw [nsq]; norm_num [wE]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp (by rw [h]; norm_num)

theorem norm_EX : ‖wE - wX‖ = 1/2 := by
  have h : ‖wE - wX‖ ^ 2 = 1/4 := by
    rw [nsq]
    simp only [wE, wX, PiLp.sub_apply, vec_c0, vec_c1, vec_c2]
    norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp (by rw [h]; norm_num)

theorem pull_E : pull wE = wE := by
  unfold pull
  rw [norm_E]
  norm_num

theorem pull_EX : pull (wE - wX) = (8 : ℝ) • (wE - wX) := by
  unfold pull
  rw [norm_EX]
  congr 1
  norm_num

theorem wD_eq : wD = wm • ((8 : ℝ) • (wE - wX) - wE) := by
  apply vext <;>
  · simp only [wD, wE, wX, wm, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vec_c0, vec_c1, vec_c2]
    norm_num

theorem wH_X : wH wX = -wD := by
  unfold wH
  rw [ell_X, zero_smul, add_zero]

theorem wH_Y (t : ℝ) : wH (wY t) = -wD := by
  unfold wH
  rw [ell_Y, zero_smul, add_zero]

theorem wH_E : wH wE = wm • wE := by
  unfold wH
  rw [ell_E]
  apply vext <;>
  · simp only [wD, wE, wK, wm, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      vec_c0, vec_c1, vec_c2]
    norm_num

theorem wq_neg {n : ℕ} {t : ℝ} (h : t < 0) : wq n t = t ^ n := if_pos h
theorem wq_nonneg_arg {n : ℕ} {t : ℝ} (h : 0 ≤ t) : wq n t = 0 := if_neg (not_lt.mpr h)

theorem wq4_nonneg (t : ℝ) : 0 ≤ wq 4 t := by
  rcases lt_or_ge t 0 with h | h
  · rw [wq_neg h]; positivity
  · rw [wq_nonneg_arg h]

theorem wq_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (wq (n + 2)) (((n : ℝ) + 2) * wq (n + 1) t) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h : HasDerivAt (fun x : ℝ => x ^ (n + 2)) (((n : ℝ) + 2) * t ^ (n + 1)) t := by
      have h0 := hasDerivAt_pow (n + 2) t
      push_cast at h0
      exact h0
    have e : wq (n + 2) =ᶠ[nhds t] fun x : ℝ => x ^ (n + 2) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact wq_neg hx
    rw [wq_neg ht]
    exact h.congr_of_eventuallyEq e
  · subst ht
    rw [wq_nonneg_arg (n := n + 1) le_rfl, mul_zero]
    have h : HasDerivAt (fun x : ℝ => x ^ (n + 2)) 0 0 := by
      simpa using hasDerivAt_pow (n + 2) (0 : ℝ)
    have h1 : HasDerivWithinAt (wq (n + 2)) 0 (Set.Iic 0) 0 := by
      refine h.hasDerivWithinAt.congr (fun x hx => ?_) ?_
      · rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with h' | h'
        · exact wq_neg h'
        · rw [h']; simp [wq]
      · simp [wq]
    have h2 : HasDerivWithinAt (wq (n + 2)) 0 (Set.Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr (fun x hx => ?_) ?_
      · exact wq_nonneg_arg (Set.mem_Ici.mp hx)
      · exact wq_nonneg_arg le_rfl
    have h3 := h1.union h2
    rw [Set.Iic_union_Ici] at h3
    exact hasDerivWithinAt_univ.mp h3
  · have e : wq (n + 2) =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact wq_nonneg_arg (le_of_lt hx)
    rw [wq_nonneg_arg (n := n + 1) ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e

theorem wq4_deriv (t : ℝ) : HasDerivAt (wq 4) (4 * wq 3 t) t := by
  have h := wq_deriv 2 t
  have e : ((2 : ℕ) : ℝ) + 2 = 4 := by norm_num
  rw [e] at h
  exact h

theorem wq3_deriv (t : ℝ) : HasDerivAt (wq 3) (3 * wq 2 t) t := by
  have h := wq_deriv 1 t
  have e : ((1 : ℕ) : ℝ) + 2 = 3 := by norm_num
  rw [e] at h
  exact h

theorem wPos_deriv (t : ℝ) : HasDerivAt wPos (wVel t) t := by
  have h := ((wq4_deriv t).smul_const wE).const_add wE
  exact h

theorem wVel_deriv (t : ℝ) : HasDerivAt wVel (wAcc t) t := by
  have h := ((wq3_deriv t).const_mul (4 : ℝ)).smul_const wE
  exact h

theorem wPos_norm (t : ℝ) : ‖wPos t‖ = 1 + wq 4 t := by
  have e : wPos t = (1 + wq 4 t) • wE := by
    unfold wPos
    module
  rw [e, norm_smul, norm_E, mul_one, Real.norm_of_nonneg (by linarith [wq4_nonneg t])]

theorem wPos_ne (t : ℝ) : wPos t ≠ 0 := by
  rw [← norm_pos_iff, wPos_norm]
  linarith [wq4_nonneg t]

theorem wPos_late {t : ℝ} (h : 0 ≤ t) : wPos t = wE := by
  unfold wPos
  rw [wq_nonneg_arg h, zero_smul, add_zero]

theorem wVel_late {t : ℝ} (h : 0 ≤ t) : wVel t = 0 := by
  unfold wVel
  rw [wq_nonneg_arg h, mul_zero, zero_smul]

theorem wA_late {t : ℝ} (h : 0 ≤ t) : wA t = 0 := by
  unfold wA wAcc
  rw [wPos_late h, pull_E, wH_E, wq_nonneg_arg h]
  simp

theorem wKn_lip (t : ℝ) (x : E3) (hx : x ≠ 0) : ∃ K : NNReal, ∃ U ∈ nhds x,
    ∀ᶠ s in nhds t, LipschitzOnWith K (wKn s) U := by
  have hp : ContDiffAt ℝ 1 pull x := by
    have h1 : ContDiffAt ℝ 1 (fun z : E3 => ‖z‖) x := contDiffAt_norm ℝ hx
    have h2 : ContDiffAt ℝ 1 (fun z : E3 => (‖z‖ ^ 3)⁻¹) x :=
      (h1.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx))
    exact h2.smul contDiffAt_id
  have he : ContDiffAt ℝ 1 ell x := by
    have h1 : ContDiffAt ℝ 1 (fun z : E3 => inner ℝ wN z) x :=
      ContDiffAt.inner ℝ contDiffAt_const contDiffAt_id
    exact h1.sub contDiffAt_const
  have hh : ContDiffAt ℝ 1 wH x := by
    have h1 : ContDiffAt ℝ 1 (fun z : E3 => ell z • wK) x := he.smul contDiffAt_const
    have h2 : ContDiffAt ℝ 1 (fun _ : E3 => -wD) x := contDiffAt_const
    exact h2.add h1
  have hg : ContDiffAt ℝ 1 (fun z : E3 => wM • pull z + wH z) x := by
    have h0 : ContDiffAt ℝ 1 (fun _ : E3 => wM) x := contDiffAt_const
    have h1 : ContDiffAt ℝ 1 (fun z : E3 => wM • pull z) x := h0.smul hp
    exact h1.add hh
  obtain ⟨K, U, hU, hL⟩ := hg.exists_lipschitzOnWith
  refine ⟨K, U, hU, Filter.Eventually.of_forall (fun s => ?_)⟩
  intro z hz y hy
  show edist ((wM • pull z + wH z) + wA s) ((wM • pull y + wH y) + wA s) ≤ _
  rw [edist_add_right]
  exact hL hz hy

def wS : Setting where
  k := 1
  n := 1
  G := 1
  c := 1
  sunMass := wM
  earthMass := wm
  neptune := 1/2
  kappa := 1/2
  mass := fun _ => wm
  radius := fun _ => wm
  formed := fun _ => -3
  radEnd := -2
  sunBirth := -1
  start := 0
  now := 1
  known := wKn
  occupied := fun _ => {0}
  G_pos := by norm_num
  c_pos := by norm_num
  sun_pos := wM_pos
  earth_pos := by norm_num [wm]
  neptune_pos := by norm_num
  kappa_pos := by norm_num
  kappa_lt := by norm_num
  mass_pos := fun _ => by norm_num [wm]
  radius_pos := fun _ => by norm_num [wm]
  rad_lt := by norm_num
  birth_le := by norm_num
  start_lt := by norm_num
  sun_mem := fun _ => Set.mem_singleton _
  known_lip := fun t x hx => wKn_lip t x (fun h => hx (Set.mem_singleton_iff.mpr h))

def wH0 : History 1 1 where
  bpos := fun _ => wPos
  bvel := fun _ => wVel
  tpos := fun _ _ => wX
  tvel := fun _ _ => 0

def wH1 : History 1 1 where
  bpos := fun _ => wPos
  bvel := fun _ => wVel
  tpos := fun _ => wY
  tvel := fun _ t => (-t) • wD

theorem wErase : ∀ j : Fin 1, (Finset.univ : Finset (Fin 1)).erase j = ∅ := by decide

theorem testAcc_empty (S : Setting) (h : History S.k S.n) (t : ℝ) (x : E3) :
    S.testAcc ∅ h t x = -((S.G * S.sunMass) • pull x) + S.known t x := by
  simp [Setting.testAcc]

theorem wAcc_univ (t : ℝ) (x : E3) :
    wS.testAcc (Finset.univ : Finset (Fin 1)) wH0 t x =
      -((1 * wM) • pull x) + wKn t x + (1 * wm) • (pull (wPos t - x) - pull (wPos t)) := by
  have e : (∑ _j : Fin 1, (1 * wm) • (pull (wPos t - x) - pull (wPos t))) =
      (1 * wm) • (pull (wPos t - x) - pull (wPos t)) := by simp
  exact congrArg (fun z => -((1 * wM) • pull x) + wKn t x + z) e

theorem wAcc_body (t : ℝ) (j : Fin 1) :
    wS.testAcc ((Finset.univ : Finset (Fin 1)).erase j) wH0 t (wPos t)
      - (1 * wm) • pull (wPos t) = wAcc t := by
  rw [wErase j]
  have e := testAcc_empty wS wH0 t (wPos t)
  have e2 : wS.testAcc (∅ : Finset (Fin 1)) wH0 t (wPos t) =
      -((1 * wM) • pull (wPos t)) + wKn t (wPos t) := e
  rw [e2]
  unfold wKn wA
  module

theorem wAcc_tno {t : ℝ} (ht : 0 ≤ t) :
    wS.testAcc (Finset.univ : Finset (Fin 1)) wH0 t wX = 0 := by
  rw [wAcc_univ]
  unfold wKn
  rw [wA_late ht, wPos_late ht, wH_X, pull_EX, pull_E, wD_eq]
  module

theorem wAcc_cf {t : ℝ} (ht : 0 ≤ t) (j : Fin 1) :
    wS.testAcc ((Finset.univ : Finset (Fin 1)).erase j) wH1 t (wY t) = (-1 : ℝ) • wD := by
  rw [wErase j]
  have e := testAcc_empty wS wH1 t (wY t)
  have e2 : wS.testAcc (∅ : Finset (Fin 1)) wH1 t (wY t) =
      -((1 * wM) • pull (wY t)) + wKn t (wY t) := e
  rw [e2]
  unfold wKn
  rw [wA_late ht, wH_Y]
  module

theorem wE_ne_X : wE ≠ wX := by
  intro h
  have h1 := ell_E
  rw [h, ell_X] at h1
  norm_num at h1

theorem wX_norm : (1/2 : ℝ) < ‖wX‖ := by
  have h : ‖wX‖ ^ 2 = 9/20 := by
    rw [nsq]; norm_num [wX]
  nlinarith [norm_nonneg wX]

def wW : World where
  S := wS
  actual := wH0
  bodies_obey := by
    intro j _ t _
    refine ⟨fun h => wPos_ne t (Set.mem_singleton_iff.mp h), ?_, wPos_deriv t, ?_⟩
    · intro i _ hij
      exact absurd (Subsingleton.elim (α := Fin 1) i j) hij
    · exact (wVel_deriv t).congr_deriv (wAcc_body t j).symm
  tnos_obey := by
    intro i t ht
    have ht0 : (0 : ℝ) ≤ t := ht.1
    refine ⟨fun h => ell_ne ell_X (Set.mem_singleton_iff.mp h), ?_, ?_, ?_⟩
    · intro j _
      show wPos t ≠ wX
      rw [wPos_late ht0]
      exact wE_ne_X
    · exact hasDerivAt_const t wX
    · exact (hasDerivAt_const t (0 : E3)).congr_deriv (wAcc_tno ht0).symm
  tno_outer := fun _ _ _ => wX_norm
  tno_bound := by
    intro i
    show ‖(0 : E3)‖ ^ 2 / 2 - (1 * wM) / ‖wX‖ < 0
    have h1 : 0 < ‖wX‖ := by linarith [wX_norm]
    have h2 : 0 < (1 * wM) / ‖wX‖ := div_pos (by linarith [wM_pos]) h1
    rw [norm_zero]
    linarith

theorem res_one (v : E3) : ‖((1 : ℕ) : ℝ)⁻¹ • ∑ _i : Fin 1, v‖ = ‖v‖ := by simp

theorem wClustered : wS.Clustered wH0 := by
  have h : wS.resultant wH0 1 = ‖apsis (1 * wM) wX 0‖ := res_one _
  have hX : 0 < ‖wX‖ := by linarith [wX_norm]
  have e : eccVec (1 * wM) wX 0 = (-‖wX‖⁻¹) • wX := by
    simp [eccVec]
  have hne : ‖eccVec (1 * wM) wX 0‖ = 1 := by
    rw [e, norm_smul, norm_neg, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hX.ne'
  have h1 : ‖apsis (1 * wM) wX 0‖ = 1 := by
    unfold apsis
    rw [norm_smul, hne]
    norm_num
  show (1/2 : ℝ) ≤ wS.resultant wH0 1
  rw [h, h1]
  norm_num

theorem wUnclustered : ¬ wS.Clustered wH1 := by
  have h : wS.resultant wH1 1 = ‖apsis (1 * wM) (wY 1) ((-1 : ℝ) • wD)‖ := res_one _
  have hY : ‖wY 1‖ ≠ 0 := (norm_pos_iff.mpr (ell_ne (ell_Y 1))).ne'
  have hv : ‖(-1 : ℝ) • wD‖ ^ 2 = 36/265 := by
    rw [nsq]
    simp only [wD, PiLp.smul_apply, smul_eq_mul, vec_c0, vec_c1, vec_c2]
    norm_num
  have hi : inner ℝ (wY 1) ((-1 : ℝ) • wD) = 0 := by
    rw [inn]
    simp only [wY, wX, wD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vec_c0, vec_c1, vec_c2]
    norm_num
  have hc : (36/265 : ℝ) / (1 * wM) - ‖wY 1‖⁻¹ = 0 := by
    have : (36/265 : ℝ) / (1 * wM) = ‖wY 1‖⁻¹ := by
      unfold wM
      rw [one_mul, div_mul_eq_div_div, div_self (by norm_num), one_div]
    rw [this, sub_self]
  have e : eccVec (1 * wM) (wY 1) ((-1 : ℝ) • wD) = 0 := by
    unfold eccVec
    rw [hv, hi, hc, zero_div, zero_smul, zero_smul, sub_zero]
  have h1 : ‖apsis (1 * wM) (wY 1) ((-1 : ℝ) • wD)‖ = 0 := by
    unfold apsis
    rw [e, smul_zero, norm_zero]
  intro hcl
  have h2 : (1/2 : ℝ) ≤ wS.resultant wH1 1 := hcl
  rw [h, h1] at h2
  norm_num at h2

theorem wY_deriv (t : ℝ) : HasDerivAt wY ((-t) • wD) t := by
  have h0 := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (-(1/2) : ℝ)
  have h1 : HasDerivAt (fun s : ℝ => -(1/2) * (s * s)) (-t) t :=
    HasDerivAt.congr_deriv h0 (by ring)
  have h2 := (h1.smul_const wD).const_add wX
  exact h2

theorem wYv_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => (-s) • wD) ((-1 : ℝ) • wD) t := by
  have h0 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have h1 := h0.smul_const wD
  exact h1

theorem wWithout (j : Fin 1) : Without wW j wH1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i ∈ (Finset.univ : Finset (Fin 1)).erase j := hi
    rw [wErase j] at hi'
    exact absurd hi' (Finset.notMem_empty _)
  · intro i t ht
    have ht0 : (0 : ℝ) ≤ t := ht.1
    refine ⟨fun h => ell_ne (ell_Y t) (Set.mem_singleton_iff.mp h), ?_, wY_deriv t, ?_⟩
    · intro l hl
      have hl' : l ∈ (Finset.univ : Finset (Fin 1)).erase j := hl
      rw [wErase j] at hl'
      exact absurd hl' (Finset.notMem_empty _)
    · exact (wYv_deriv t).congr_deriv (wAcc_cf ht0 j).symm
  · intro i hij
    exact absurd (Subsingleton.elim (α := Fin 1) i j) hij
  · intro i
    constructor
    · show wY 0 = wX
      simp [wY]
    · show (-(0 : ℝ)) • wD = 0
      simp

theorem wCaptured (j : Fin 1) : Captured wW j := by
  have hM := wM_pos
  have hM1 := wM_le
  refine ⟨(-1 : ℝ), (0 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · show (-1 : ℝ) ≤ -1
    exact le_rfl
  · norm_num
  · show (0 : ℝ) ≤ 1
    norm_num
  · show 0 < ‖wVel (-1)‖ ^ 2 / 2 - (1 * (wM + wm)) / ‖wPos (-1)‖
    have h3 : wq 3 (-1) = -1 := by
      rw [wq_neg (by norm_num)]; norm_num
    have h4 : wq 4 (-1) = 1 := by
      rw [wq_neg (by norm_num)]; norm_num
    have hv : ‖wVel (-1)‖ = 4 := by
      unfold wVel
      rw [h3, norm_smul, norm_E, Real.norm_eq_abs]
      norm_num
    rw [hv, wPos_norm, h4]
    unfold wm
    linarith
  · intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht.1
    constructor
    · show ‖wVel t‖ ^ 2 / 2 - (1 * (wM + wm)) / ‖wPos t‖ < 0
      rw [wVel_late ht0, wPos_late ht0, norm_E, norm_zero]
      unfold wm
      linarith
    · show (1/2 : ℝ) < ‖wPos t‖
      rw [wPos_late ht0, norm_E]
      norm_num

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨wW, (0 : Fin 1), ⟨wClustered, wH1, wWithout 0, wUnclustered⟩, ?_, ?_, ?_, ?_,
    wCaptured 0⟩
  · intro i _
    exact Subsingleton.elim (α := Fin 1) i 0
  · show wm ≤ 2 * 1 * wm / 1 ^ 2
    norm_num [wm]
  · show (-3 : ℝ) < -2
    norm_num
  · show wm / 2 ≤ wm ∧ wm ≤ 20 * wm
    constructor <;> norm_num [wm]

def eS : Setting where
  k := 0
  n := 0
  G := 1
  c := 1
  sunMass := 1
  earthMass := 1
  neptune := 1
  kappa := 1/2
  mass := fun _ => 1
  radius := fun _ => 1
  formed := fun _ => 0
  radEnd := 0
  sunBirth := 1
  start := 1
  now := 2
  known := fun _ _ => 0
  occupied := fun _ => {0}
  G_pos := by norm_num
  c_pos := by norm_num
  sun_pos := by norm_num
  earth_pos := by norm_num
  neptune_pos := by norm_num
  kappa_pos := by norm_num
  kappa_lt := by norm_num
  mass_pos := fun _ => by norm_num
  radius_pos := fun _ => by norm_num
  rad_lt := by norm_num
  birth_le := by norm_num
  start_lt := by norm_num
  sun_mem := fun _ => Set.mem_singleton _
  known_lip := fun _ _ _ => ⟨0, Set.univ, Filter.univ_mem,
    Filter.Eventually.of_forall (fun _ => by intro x _ y _; simp)⟩

def eH : History 0 0 where
  bpos := fun _ _ => 0
  bvel := fun _ _ => 0
  tpos := fun _ _ => 0
  tvel := fun _ _ => 0

def eW : World where
  S := eS
  actual := eH
  bodies_obey := fun j => Fin.elim0 (show Fin 0 from j)
  tnos_obey := fun i => Fin.elim0 (show Fin 0 from i)
  tno_outer := fun i => Fin.elim0 (show Fin 0 from i)
  tno_bound := fun i => Fin.elim0 (show Fin 0 from i)

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨eW, ?_⟩
  rintro ⟨j, _⟩
  exact Fin.elim0 (show Fin 0 from j)

-- @@ Stmt
/-- Squared specific angular momentum of the relative state, as a Gram determinant. -/
def gram (y v : E3) : ℝ := ‖y‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ y v) ^ 2

/-- Relative Newtonian two-body path around a mass with parameter `μ`, on an interval
containing time zero (the present), never through the exact centre. -/
def Coast (μ : ℝ) (y v : ℝ → E3) (lo hi : ℝ) : Prop :=
  lo ≤ 0 ∧ 0 ≤ hi ∧ ∀ t ∈ Set.Icc lo hi,
    y t ≠ 0 ∧ HasDerivAt y (v t) t ∧ HasDerivAt v (-(μ • pull (y t))) t

/-- If the two-body path fixed by the present relative state of a distant small body and a
shaping body ever touches the shaping body, then the contact is at light speed up to the
present binding term, the angular momentum is tiny, and the eccentricity barely exceeds one. -/
def Result (w : World) : Prop :=
  ∀ j, Shapes w j → ∀ i, ∀ (y v : ℝ → E3) (lo hi : ℝ),
    Coast (w.S.G * w.S.mass j) y v lo hi →
    y 0 = w.actual.tpos i w.S.now - w.actual.bpos j w.S.now →
    v 0 = w.actual.tvel i w.S.now - w.actual.bvel j w.S.now →
    ∀ t ∈ Set.Icc lo hi, ‖y t‖ ≤ w.S.radius j →
      w.S.c ^ 2 ≤ ‖v t‖ ^ 2 + 2 * (w.S.G * w.S.mass j) / ‖y 0‖ ∧
      gram (y 0) (v 0) ≤ (40 * (w.S.G * w.S.earthMass) / w.S.c) ^ 2 *
        (1 + 8 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune) / w.S.c ^ 2) ∧
      ‖eccVec (w.S.G * w.S.mass j) (y 0) (v 0)‖ ≤
        1 + 16 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune) / w.S.c ^ 2

-- @@ Proof
theorem const_of {f : ℝ → ℝ} {lo hi : ℝ}
    (h : ∀ t ∈ Set.Icc lo hi, HasDerivAt f 0 t) {s t : ℝ}
    (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) : f s = f t := by
  have e := constant_of_has_deriv_right_zero
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
  exact (e s hs).trans (e t ht).symm

theorem dnorm {y : ℝ → E3} {y' : E3} {t : ℝ} (hy : HasDerivAt y y' t) (h0 : y t ≠ 0) :
    HasDerivAt (fun s => ‖y s‖) ((inner ℝ (y t) y' : ℝ) / ‖y t‖) t := by
  have hp : 0 < ‖y t‖ := norm_pos_iff.mpr h0
  have hq : HasDerivAt (fun s => (inner ℝ (y s) (y s) : ℝ))
      ((inner ℝ (y t) y' : ℝ) + (inner ℝ y' (y t) : ℝ)) t := HasDerivAt.inner ℝ hy hy
  have hne : (inner ℝ (y t) (y t) : ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact (pow_pos hp 2).ne'
  have h1 : HasDerivAt (fun s => Real.sqrt (inner ℝ (y s) (y s) : ℝ))
      (((inner ℝ (y t) y' : ℝ) + (inner ℝ y' (y t) : ℝ)) /
        (2 * Real.sqrt (inner ℝ (y t) (y t) : ℝ))) t := hq.sqrt hne
  have e : (fun s => ‖y s‖) = fun s => Real.sqrt (inner ℝ (y s) (y s) : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine h1.congr_deriv ?_
  rw [real_inner_self_eq_norm_sq (y t), Real.sqrt_sq (norm_nonneg _),
    real_inner_comm (y t) y', ← two_mul, mul_div_mul_left _ _ two_ne_zero]

theorem inn_va (μ : ℝ) (y v : E3) :
    (inner ℝ v (-(μ • pull y)) : ℝ) = -(μ * ((‖y‖ ^ 3)⁻¹ * (inner ℝ y v : ℝ))) := by
  unfold pull
  rw [inner_neg_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm y v]

theorem inn_av (μ : ℝ) (y v : E3) :
    (inner ℝ (-(μ • pull y)) v : ℝ) = -(μ * ((‖y‖ ^ 3)⁻¹ * (inner ℝ y v : ℝ))) :=
  (real_inner_comm _ _).trans (inn_va μ y v)

theorem dE {μ : ℝ} {y v : ℝ → E3} {t : ℝ} (h0 : y t ≠ 0) (hy : HasDerivAt y (v t) t)
    (hv : HasDerivAt v (-(μ • pull (y t))) t) :
    HasDerivAt (fun s => energy μ (y s) (v s)) 0 t := by
  have hp : 0 < ‖y t‖ := norm_pos_iff.mpr h0
  have hn := dnorm hy h0
  have hvv : HasDerivAt (fun s => (inner ℝ (v s) (v s) : ℝ))
      ((inner ℝ (v t) (-(μ • pull (y t))) : ℝ) + (inner ℝ (-(μ • pull (y t))) (v t) : ℝ)) t :=
    HasDerivAt.inner ℝ hv hv
  have hi : HasDerivAt (fun s => (‖y s‖)⁻¹)
      (-((inner ℝ (y t) (v t) : ℝ) / ‖y t‖) / ‖y t‖ ^ 2) t := hn.inv hp.ne'
  have h : HasDerivAt (fun s => (inner ℝ (v s) (v s) : ℝ) / 2 - μ * (‖y s‖)⁻¹)
      (((inner ℝ (v t) (-(μ • pull (y t))) : ℝ) + (inner ℝ (-(μ • pull (y t))) (v t) : ℝ)) / 2
        - μ * (-((inner ℝ (y t) (v t) : ℝ) / ‖y t‖) / ‖y t‖ ^ 2)) t :=
    (hvv.div_const 2).sub (hi.const_mul μ)
  have e : (fun s => energy μ (y s) (v s)) =
      fun s => (inner ℝ (v s) (v s) : ℝ) / 2 - μ * (‖y s‖)⁻¹ := by
    funext s
    unfold energy
    rw [real_inner_self_eq_norm_sq, div_eq_mul_inv μ]
  rw [e]
  refine h.congr_deriv ?_
  rw [inn_va, inn_av]
  ring

theorem dG {μ : ℝ} {y v : ℝ → E3} {t : ℝ} (hy : HasDerivAt y (v t) t)
    (hv : HasDerivAt v (-(μ • pull (y t))) t) :
    HasDerivAt (fun s => gram (y s) (v s)) 0 t := by
  have hA : HasDerivAt (fun s => (inner ℝ (y s) (y s) : ℝ))
      ((inner ℝ (y t) (v t) : ℝ) + (inner ℝ (v t) (y t) : ℝ)) t := HasDerivAt.inner ℝ hy hy
  have hB : HasDerivAt (fun s => (inner ℝ (v s) (v s) : ℝ))
      ((inner ℝ (v t) (-(μ • pull (y t))) : ℝ) + (inner ℝ (-(μ • pull (y t))) (v t) : ℝ)) t :=
    HasDerivAt.inner ℝ hv hv
  have hC : HasDerivAt (fun s => (inner ℝ (y s) (v s) : ℝ))
      ((inner ℝ (y t) (-(μ • pull (y t))) : ℝ) + (inner ℝ (v t) (v t) : ℝ)) t :=
    HasDerivAt.inner ℝ hy hv
  have h : HasDerivAt (fun s => (inner ℝ (y s) (y s) : ℝ) * (inner ℝ (v s) (v s) : ℝ)
        - (inner ℝ (y s) (v s) : ℝ) * (inner ℝ (y s) (v s) : ℝ))
      ((((inner ℝ (y t) (v t) : ℝ) + (inner ℝ (v t) (y t) : ℝ)) * (inner ℝ (v t) (v t) : ℝ)
        + (inner ℝ (y t) (y t) : ℝ) * ((inner ℝ (v t) (-(μ • pull (y t))) : ℝ)
          + (inner ℝ (-(μ • pull (y t))) (v t) : ℝ)))
        - (((inner ℝ (y t) (-(μ • pull (y t))) : ℝ) + (inner ℝ (v t) (v t) : ℝ))
            * (inner ℝ (y t) (v t) : ℝ)
          + (inner ℝ (y t) (v t) : ℝ)
            * ((inner ℝ (y t) (-(μ • pull (y t))) : ℝ) + (inner ℝ (v t) (v t) : ℝ)))) t :=
    (hA.mul hB).sub (hC.mul hC)
  have e : (fun s => gram (y s) (v s)) =
      fun s => (inner ℝ (y s) (y s) : ℝ) * (inner ℝ (v s) (v s) : ℝ)
        - (inner ℝ (y s) (v s) : ℝ) * (inner ℝ (y s) (v s) : ℝ) := by
    funext s
    unfold gram
    rw [real_inner_self_eq_norm_sq (y s), real_inner_self_eq_norm_sq (v s)]
    ring
  rw [e]
  refine h.congr_deriv ?_
  rw [inn_va μ (y t) (v t), inn_av μ (y t) (v t), inn_va μ (y t) (y t),
    real_inner_comm (y t) (v t)]
  ring

theorem ecc_alg (n V C μ k m : ℝ) (hk : n * k = 1) (hm : μ * m = 1) :
    (V ^ 2 * m - k) ^ 2 * n ^ 2 - 2 * ((V ^ 2 * m - k) * ((C * m) * C)) + (C * m) ^ 2 * V ^ 2
      = 1 + 2 * (V ^ 2 / 2 - μ * k) * (n ^ 2 * V ^ 2 - C ^ 2) * m ^ 2 := by
  linear_combination (n * k + 1) * hk + (2 * V ^ 2 * k * n ^ 2 * m - 2 * k * m * C ^ 2) * hm

theorem ecc_sq {μ m : ℝ} (hm : μ * m = 1) {x v : E3} (hx : x ≠ 0) :
    ‖eccVec μ x v‖ ^ 2 = 1 + 2 * energy μ x v * gram x v * m ^ 2 := by
  have hn : ‖x‖ * ‖x‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)
  have hmi : μ⁻¹ = m := inv_eq_of_mul_eq_one_right hm
  have key := ecc_alg ‖x‖ ‖v‖ (inner ℝ x v) μ ‖x‖⁻¹ m hn hm
  have e1 : eccVec μ x v = (‖v‖ ^ 2 * m - ‖x‖⁻¹) • x - ((inner ℝ x v : ℝ) * m) • v := by
    unfold eccVec
    rw [div_eq_mul_inv, div_eq_mul_inv, hmi]
  have e2 : energy μ x v = ‖v‖ ^ 2 / 2 - μ * ‖x‖⁻¹ := by
    unfold energy
    rw [div_eq_mul_inv μ]
  rw [e1, e2, norm_sub_sq_real]
  unfold gram
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination key

theorem sqle {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hn
  have hn' : b < a := lt_of_not_ge hn
  nlinarith [mul_pos (sub_pos.mpr hn') (sub_pos.mpr hn'), mul_nonneg hb (sub_pos.mpr hn').le]

theorem speed_le {μ Q N : ℝ} {x v : E3} (hN : 0 < N) (hx : N < ‖x‖) (hQ0 : 0 ≤ Q)
    (hQ : μ ≤ Q) (hE : energy μ x v < 0) : ‖v‖ ^ 2 ≤ 2 * (Q / N) := by
  have h1 : μ / ‖x‖ ≤ Q / N := div_le_div₀ hQ0 hQ hN hx.le
  unfold energy at hE
  linarith

theorem rel_speed (a b : E3) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem gram_nonneg (y v : E3) : 0 ≤ gram y v := by
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
  rw [sq_abs, mul_pow] at h2
  unfold gram
  linarith

theorem gram_le {μ : ℝ} {y v : E3} (hp : 0 < ‖y‖) :
    gram y v ≤ 2 * energy μ y v * ‖y‖ ^ 2 + 2 * μ * ‖y‖ := by
  have key : ∀ q V r : ℝ, q * r = μ →
      2 * (V ^ 2 / 2 - q) * r ^ 2 + 2 * μ * r = r ^ 2 * V ^ 2 := by
    intro q V r h
    linear_combination (-2 * r) * h
  have h := key (μ / ‖y‖) ‖v‖ ‖y‖ (div_mul_cancel₀ _ hp.ne')
  unfold gram energy
  rw [h]
  linarith [sq_nonneg (inner ℝ y v : ℝ)]

theorem touch {μ c W : ℝ} {y0 v0 y1 v1 : E3} (hμ : 0 < μ) (hc : 0 < c) (hW : 0 ≤ W)
    (h0 : y0 ≠ 0) (h1 : y1 ≠ 0) (hE : energy μ y1 v1 = energy μ y0 v0)
    (hL : gram y1 v1 = gram y0 v0) (hv : ‖v0‖ ^ 2 ≤ 8 * W) (hr : ‖y1‖ ≤ 2 * μ / c ^ 2) :
    c ^ 2 ≤ ‖v1‖ ^ 2 + 2 * μ / ‖y0‖ ∧
    gram y0 v0 ≤ (2 * μ / c) ^ 2 * (1 + 8 * W / c ^ 2) ∧
    ‖eccVec μ y0 v0‖ ≤ 1 + 16 * W / c ^ 2 := by
  have hp : 0 < ‖y1‖ := norm_pos_iff.mpr h1
  have hp0 : 0 < ‖y0‖ := norm_pos_iff.mpr h0
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have hr' : ‖y1‖ * c ^ 2 ≤ 2 * μ := (le_div_iff₀ hc2).mp hr
  have hA : c ^ 2 ≤ 2 * (μ / ‖y1‖) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith
  have hpot : 0 ≤ μ / ‖y0‖ := (div_pos hμ hp0).le
  have hEle : energy μ y0 v0 ≤ 4 * W := by
    unfold energy
    linarith
  have hg : gram y0 v0 ≤ 2 * energy μ y0 v0 * ‖y1‖ ^ 2 + 2 * μ * ‖y1‖ := by
    rw [← hL, ← hE]
    exact gram_le hp
  have hgn := gram_nonneg y0 v0
  refine ⟨?_, ?_, ?_⟩
  · have e0 : 2 * μ / ‖y0‖ = 2 * (μ / ‖y0‖) := mul_div_assoc _ _ _
    have hE' := hE
    unfold energy at hE'
    rw [e0]
    linarith [sq_nonneg ‖v0‖]
  · obtain ⟨S, hS⟩ : ∃ S, S = 2 * μ / c ^ 2 := ⟨_, rfl⟩
    rw [← hS] at hr
    have a1 : energy μ y0 v0 * ‖y1‖ ^ 2 ≤ 4 * W * ‖y1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hEle (sq_nonneg _)
    have a2 : ‖y1‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hp.le hr 2
    have a3 : W * ‖y1‖ ^ 2 ≤ W * S ^ 2 := mul_le_mul_of_nonneg_left a2 hW
    have a4 : μ * ‖y1‖ ≤ μ * S := mul_le_mul_of_nonneg_left hr hμ.le
    have a5 : (2 * μ / c) ^ 2 * (1 + 8 * W / c ^ 2) = 8 * (W * S ^ 2) + 2 * (μ * S) := by
      rw [hS]
      ring
    rw [a5]
    nlinarith
  · obtain ⟨k, hkd⟩ : ∃ k, k = μ⁻¹ := ⟨_, rfl⟩
    have hk : μ * k = 1 := by
      rw [hkd]
      exact mul_inv_cancel₀ hμ.ne'
    have hk0 : 0 < k := by
      rw [hkd]
      exact inv_pos.mpr hμ
    have hecc : ‖eccVec μ y0 v0‖ ^ 2 = 1 + 2 * energy μ y0 v0 * gram y0 v0 * k ^ 2 :=
      ecc_sq hk h0
    have hz : ‖y1‖ * k ≤ 2 / c ^ 2 := by
      rw [le_div_iff₀ hc2]
      calc ‖y1‖ * k * c ^ 2 = (‖y1‖ * c ^ 2) * k := by ring
        _ ≤ 2 * μ * k := mul_le_mul_of_nonneg_right hr' hk0.le
        _ = 2 := by rw [mul_assoc, hk, mul_one]
    have b0 : 0 ≤ 16 * W / c ^ 2 := div_nonneg (by linarith) hc2.le
    rcases le_total 0 (energy μ y0 v0) with hs | hs
    · have c1 := mul_le_mul_of_nonneg_left hg (mul_nonneg hs (sq_nonneg k))
      have c2 : (1 + 2 * energy μ y0 v0 * (‖y1‖ * k)) ^ 2 =
          1 + 2 * (energy μ y0 v0 * k ^ 2 *
            (2 * energy μ y0 v0 * ‖y1‖ ^ 2 + 2 * μ * ‖y1‖)) := by
        linear_combination (-4 * energy μ y0 v0 * ‖y1‖ * k) * hk
      have c3 : ‖eccVec μ y0 v0‖ ^ 2 ≤ (1 + 2 * energy μ y0 v0 * (‖y1‖ * k)) ^ 2 := by
        rw [hecc, c2]
        linarith
      have hrk : 0 ≤ ‖y1‖ * k := (mul_pos hp hk0).le
      have c4 : 0 ≤ 1 + 2 * energy μ y0 v0 * (‖y1‖ * k) := by
        have := mul_nonneg hs hrk
        linarith
      have c5 := sqle c4 c3
      have c6 : energy μ y0 v0 * (‖y1‖ * k) ≤ 4 * W * (2 / c ^ 2) :=
        mul_le_mul hEle hz hrk (by linarith)
      have c7 : 16 * W / c ^ 2 = 2 * (4 * W * (2 / c ^ 2)) := by ring
      rw [c7]
      linarith
    · have d1 := mul_nonneg (neg_nonneg.mpr hs) (mul_nonneg hgn (sq_nonneg k))
      have d2 : ‖eccVec μ y0 v0‖ ^ 2 ≤ 1 ^ 2 := by
        rw [hecc]
        linarith
      have d3 := sqle zero_le_one d2
      linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨j0, _, huniq, hBH, _, hM, hcap⟩
  intro j hs i y v lo hi hco hy0 hv0 t ht hcontact
  have hj := huniq j hs
  rw [← hj] at hBH hM hcap
  obtain ⟨s, tc, _, _, htc, _, hb⟩ := hcap
  obtain ⟨hbE, hbN⟩ := hb w.S.now ⟨htc, le_rfl⟩
  have hG := w.S.G_pos
  have hcp := w.S.c_pos
  have hSun := w.S.sun_pos
  have hEa := w.S.earth_pos
  have hN := w.S.neptune_pos
  have hm := w.S.mass_pos j
  have hm2 : w.S.mass j ≤ 20 * w.S.earthMass := hM.2
  obtain ⟨hlo, hhi, hode⟩ := hco
  have hz : (0 : ℝ) ∈ Set.Icc lo hi := ⟨hlo, hhi⟩
  have hQ0 : 0 ≤ w.S.G * (w.S.sunMass + 20 * w.S.earthMass) := by positivity
  have hW : 0 ≤ w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune :=
    div_nonneg hQ0 hN.le
  have sb : ‖w.actual.bvel j w.S.now‖ ^ 2 ≤
      2 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune) :=
    speed_le hN hbN hQ0 (mul_le_mul_of_nonneg_left (by linarith) hG.le) hbE
  have st : ‖w.actual.tvel i w.S.now‖ ^ 2 ≤
      2 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune) :=
    speed_le hN (w.tno_outer i w.S.now ⟨w.S.start_lt.le, le_rfl⟩) hQ0
      (mul_le_mul_of_nonneg_left (by linarith) hG.le) (w.tno_bound i)
  have hv8 : ‖v 0‖ ^ 2 ≤
      8 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune) := by
    rw [hv0]
    have := rel_speed (w.actual.tvel i w.S.now) (w.actual.bvel j w.S.now)
    linarith
  have hR : w.S.radius j ≤ 2 * (w.S.G * w.S.mass j) / w.S.c ^ 2 := by
    rw [← mul_assoc]
    exact hBH
  have cE : energy (w.S.G * w.S.mass j) (y t) (v t) =
      energy (w.S.G * w.S.mass j) (y 0) (v 0) :=
    const_of (f := fun s => energy (w.S.G * w.S.mass j) (y s) (v s))
      (fun s hs => dE (hode s hs).1 (hode s hs).2.1 (hode s hs).2.2) ht hz
  have cL : gram (y t) (v t) = gram (y 0) (v 0) :=
    const_of (f := fun s => gram (y s) (v s))
      (fun s hs => dG (hode s hs).2.1 (hode s hs).2.2) ht hz
  obtain ⟨r1, r2, r3⟩ := touch (mul_pos hG hm) hcp hW (hode 0 hz).1 (hode t ht).1 cE cL hv8
    (hcontact.trans hR)
  refine ⟨r1, r2.trans ?_, r3⟩
  have k1 : 2 * (w.S.G * w.S.mass j) ≤ 40 * (w.S.G * w.S.earthMass) := by
    have := mul_le_mul_of_nonneg_left hm2 hG.le
    linarith
  have k0 : 0 ≤ 2 * (w.S.G * w.S.mass j) := by positivity
  have k2 : 2 * (w.S.G * w.S.mass j) / w.S.c ≤ 40 * (w.S.G * w.S.earthMass) / w.S.c :=
    div_le_div₀ (k0.trans k1) k1 hcp le_rfl
  have k3 : 0 ≤ 8 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune) / w.S.c ^ 2 :=
    div_nonneg (by linarith) (pow_pos hcp 2).le
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg k0 hcp.le) k2 2) (by linarith)

/-- Change only the radii. -/
def fatS (S : Setting) (r : ℝ) (hr : 0 < r) : Setting :=
  { S with
    radius := fun _ => r
    radius_pos := fun _ => hr }

def fatW (w : World) (r : ℝ) (hr : 0 < r) : World where
  S := fatS w.S r hr
  actual := w.actual
  bodies_obey := w.bodies_obey
  tnos_obey := w.tnos_obey
  tno_outer := w.tno_outer
  tno_bound := w.tno_bound

theorem shapes_fat (w : World) (r : ℝ) (hr : 0 < r) (j : Fin w.S.k) (h : Shapes w j) :
    Shapes (fatW w r hr) j := h

theorem captured_fat (w : World) (r : ℝ) (hr : 0 < r) (j : Fin w.S.k) (h : Captured w j) :
    Captured (fatW w r hr) j := h

theorem prim_fat (w : World) (r : ℝ) (hr : 0 < r) (j : Fin w.S.k) (h : IsPrimordial w j) :
    IsPrimordial (fatW w r hr) j := h

theorem few_fat (w : World) (r : ℝ) (hr : 0 < r) (j : Fin w.S.k) (h : FewEarthMasses w j) :
    FewEarthMasses (fatW w r hr) j := h

def na : E3 := -((1 * wm) • pull (wX - wE))
def ny (s : ℝ) : E3 := (wX - wE) + (1 / 2 * (s * s)) • na
def nv (s : ℝ) : E3 := s • na

theorem ny_zero : ny 0 = wX - wE := by simp [ny]
theorem nv_zero : nv 0 = 0 := by simp [nv]

theorem ny_norm : ‖ny 0‖ = 1 / 2 := by
  rw [ny_zero, norm_sub_rev]
  exact norm_EX

theorem ny_deriv (t : ℝ) : HasDerivAt ny (nv t) t := by
  have h0 := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (1 / 2 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ => 1 / 2 * (s * s)) t t :=
    HasDerivAt.congr_deriv h0 (by ring)
  have h2 := (h1.smul_const na).const_add (wX - wE)
  exact h2

theorem nv_deriv (t : ℝ) : HasDerivAt nv na t := by
  have h0 := (hasDerivAt_id' t).smul_const na
  exact HasDerivAt.congr_deriv h0 (one_smul _ _)

theorem n_coast : Coast (1 * wm) ny nv 0 0 := by
  refine ⟨le_rfl, le_rfl, ?_⟩
  intro t ht
  have e : t = 0 := le_antisymm ht.2 ht.1
  rw [e]
  refine ⟨?_, ny_deriv 0, ?_⟩
  · rw [← norm_pos_iff, ny_norm]
    norm_num
  · rw [ny_zero]
    exact nv_deriv 0

theorem half_pos' : (0 : ℝ) < 1 / 2 := by norm_num

/-- All parts of the claim except the black hole clause hold, and the result fails. -/
theorem needs_strong : ∃ w : World, (∃ j, Shapes w j ∧ (∀ i, Shapes w i → i = j) ∧
    IsPrimordial w j ∧ FewEarthMasses w j ∧ Captured w j) ∧ ¬ Result w := by
  have hS : Shapes wW (0 : Fin 1) := ⟨wClustered, wH1, wWithout 0, wUnclustered⟩
  have hP : IsPrimordial wW (0 : Fin 1) := by
    show (-3 : ℝ) < -2
    norm_num
  have hF : FewEarthMasses wW (0 : Fin 1) := by
    show wm / 2 ≤ wm ∧ wm ≤ 20 * wm
    constructor <;> norm_num [wm]
  refine ⟨fatW wW (1 / 2) half_pos', ⟨(0 : Fin 1), shapes_fat wW _ _ (0 : Fin 1) hS, ?_,
    prim_fat wW _ _ (0 : Fin 1) hP, few_fat wW _ _ (0 : Fin 1) hF,
    captured_fat wW _ _ (0 : Fin 1) (wCaptured 0)⟩, ?_⟩
  · intro i _
    exact Subsingleton.elim (α := Fin 1) i 0
  · intro hres
    have p0 : ny 0 = wX - wPos 1 := by
      rw [wPos_late (by norm_num), ny_zero]
    have q0 : nv 0 = 0 - wVel 1 := by
      rw [wVel_late (by norm_num), nv_zero, sub_zero]
    have hct : ‖ny 0‖ ≤ 1 / 2 := ny_norm.le
    have h1 : (1 : ℝ) ^ 2 ≤ ‖nv 0‖ ^ 2 + 2 * (1 * wm) / ‖ny 0‖ :=
      (hres (0 : Fin 1) (shapes_fat wW _ _ (0 : Fin 1) hS) (0 : Fin 1) ny nv 0 0 n_coast p0 q0 0
        ⟨le_rfl, le_rfl⟩ hct).1
    rw [ny_norm, nv_zero, norm_zero] at h1
    norm_num [wm] at h1

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, _, h⟩ := needs_strong
  exact ⟨w, h⟩
