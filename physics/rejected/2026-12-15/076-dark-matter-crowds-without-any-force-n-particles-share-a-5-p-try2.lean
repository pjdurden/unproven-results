-- @@ Hyp
/-! Fuzzy dark matter (Hui, Ostriker, Tremaine, Witten 2016).
    SI constants (CODATA exact or recommended values). -/
def hbar : ℝ := 1.054571817e-34        -- J s
def cLight : ℝ := 299792458            -- m / s
def eV : ℝ := 1.602176634e-19          -- J
def kpc : ℝ := 3.0856775814913673e19   -- m

/-- A model world: one candidate dark-matter particle species and the
    galactic setting it lives in. The fields are only modelling data and
    sanity assumptions. Nothing about the hypothesis is built in. -/
structure World : Type where
  /-- twice the spin of the dark-matter particle (spin = twiceSpin / 2) -/
  twiceSpin : ℕ
  /-- rest mass of the particle, in eV (m c² / eV) -/
  massEV : ℝ
  massEV_pos : 0 < massEV
  /-- fraction of the total dark-matter density made of this species -/
  fraction : ℝ
  fraction_nonneg : 0 ≤ fraction
  fraction_le_one : fraction ≤ 1
  /-- typical speed of the particles in galactic halos (m/s) -/
  vHalo : ℝ
  vHalo_pos : 0 < vHalo
  vHalo_lt_c : vHalo < cLight

/-- Non-relativistic de Broglie wavelength λ = 2πħ / (m v),
    with m = massEV · eV / c², in metres. -/
def deBroglie (w : World) : ℝ :=
  2 * Real.pi * hbar * cLight ^ 2 / (w.massEV * eV * w.vHalo)

/-- The claim: all of dark matter is a boson (integer spin) with mass
    between 1e-22 and 1e-20 eV, and its de Broglie wavelength in galactic
    halos is on the kiloparsec scale (taken here as 0.1 kpc to 10 kpc). -/
def Hypothesis (w : World) : Prop :=
  Even w.twiceSpin ∧
  w.fraction = 1 ∧
  (1e-22 ≤ w.massEV ∧ w.massEV ≤ 1e-20) ∧
  (kpc / 10 ≤ deBroglie w ∧ deBroglie w ≤ 10 * kpc)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨⟨0, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  unfold Hypothesis deBroglie
  dsimp only
  refine ⟨⟨0, rfl⟩, rfl, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · unfold kpc hbar cLight eV
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.pi_gt_three, Real.pi_le_four]
  · unfold kpc hbar cLight eV
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [Real.pi_gt_three, Real.pi_le_four]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨⟨0, 1e-22, by norm_num, 0, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, ?_⟩
  intro h
  have h1 := h.2.1
  dsimp only at h1
  norm_num at h1

-- @@ Stmt
/-- Physical space, coordinates in metres. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Phase m v·x / hbar of a free particle with velocity `v` at position `x`,
    with m = massEV * eV / c^2. -/
def phase (w : World) (v x : Space) : ℝ :=
  w.massEV * eV / cLight ^ 2 / hbar * (inner ℝ v x : ℝ)

/-- Matter wave of a free particle with velocity `v`, at position `x`. -/
def planeWave (w : World) (v x : Space) : ℂ :=
  Complex.exp ((phase w v x : ℂ) * Complex.I)

/-- Sign picked up when identical particles are exchanged by `σ`:
    always 1 for integer spin, the sign of `σ` for half-integer spin. -/
def exchangeSign (w : World) {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : ℂ :=
  (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ w.twiceSpin

/-- Amplitude for identical particles, labelled by `α`, with velocities
    `vel (m i)`, to be found at the places `x i`, summed over all exchanges. -/
def amplitude (w : World) {α ι : Type} [Fintype α] [DecidableEq α]
    (vel : ι → Space) (m : α → ι) (x : α → Space) : ℂ :=
  ∑ σ : Equiv.Perm α, exchangeSign w σ * ∏ i, planeWave w (vel (m i)) (x (σ i))

/-- Joint density of identical particles at the places `x i`, when each
    velocity is drawn independently and equals `vel a` with probability `P a`.
    Unit: the value 1 is the joint density of unrelated particles. -/
def jointDensity (w : World) {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space) (x : α → Space) : ℝ :=
  ∑ m : α → ι, (∏ i, P (m i)) *
    (‖amplitude w vel m x‖ ^ 2 / ((Fintype.card α).factorial : ℝ))

/-- Contribution of the case in which exactly the particles in `S` belong to
    the species, while the others are unrelated to everything. -/
def crowdTerm (w : World) {ι : Type} [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space) {n : ℕ} (x : Fin n → Space)
    (S : Finset (Fin n)) : ℝ :=
  w.fraction ^ S.card * (1 - w.fraction) ^ (n - S.card) *
    jointDensity w P vel (fun i : ↥S => x i)

/-- How many times more likely than chance it is to find `n` dark matter
    particles at the places `x i`. -/
def crowding (w : World) {ι : Type} [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space) {n : ℕ} (x : Fin n → Space) : ℝ :=
  ∑ S : Finset (Fin n), crowdTerm w P vel x S

/-- For every velocity distribution with speeds up to the halo speed, `n` dark
    matter particles are found at any `n` places within 5 parsecs of a common
    point at least `n! * 0.9 ^ n` times more often than chance. -/
def Result (w : World) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ι → ℝ) (vel : ι → Space),
    (∀ a, 0 ≤ P a) → ∑ a, P a = 1 → (∀ a, ‖vel a‖ ≤ w.vHalo) →
    ∀ (n : ℕ) (x : Fin n → Space) (c : Space),
      (∀ i, dist (x i) c ≤ kpc / 200) →
      (n.factorial : ℝ) * 0.9 ^ n ≤ crowding w P vel x

-- @@ Proof
theorem hbar_pos : 0 < hbar := by unfold hbar; norm_num
theorem cLight_pos : 0 < cLight := by unfold cLight; norm_num
theorem eV_pos : 0 < eV := by unfold eV; norm_num
theorem kpc_pos : 0 < kpc := by unfold kpc; norm_num

/-- Step 1: within 5 pc every allowed wave turns by at most pi / 10. -/
theorem cos_large (w : World) (hw : kpc / 10 ≤ deBroglie w) (v y : Space)
    (hv : ‖v‖ ≤ w.vHalo) (hy : ‖y‖ ≤ kpc / 200) :
    (0.95 : ℝ) ≤ Real.cos (phase w v y) := by
  have hK : 0 ≤ w.massEV * eV / cLight ^ 2 / hbar :=
    (div_pos (div_pos (mul_pos w.massEV_pos eV_pos) (pow_pos cLight_pos 2)) hbar_pos).le
  have hin : |(inner ℝ v y : ℝ)| ≤ w.vHalo * (kpc / 200) :=
    (abs_real_inner_le_norm v y).trans
      (mul_le_mul hv hy (norm_nonneg _) w.vHalo_pos.le)
  have hth : |phase w v y| ≤
      w.massEV * eV / cLight ^ 2 / hbar * (w.vHalo * (kpc / 200)) := by
    unfold phase
    rw [abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left hin hK
  have hwave : kpc / 10 * (w.massEV * eV * w.vHalo) ≤
      2 * Real.pi * hbar * cLight ^ 2 := by
    unfold deBroglie at hw
    exact (le_div_iff₀ (mul_pos (mul_pos w.massEV_pos eV_pos) w.vHalo_pos)).1 hw
  have hD : 0 < 20 * (hbar * cLight ^ 2) :=
    mul_pos (by norm_num) (mul_pos hbar_pos (pow_pos cLight_pos 2))
  have heq : w.massEV * eV / cLight ^ 2 / hbar * (w.vHalo * (kpc / 200)) =
      (kpc / 10 * (w.massEV * eV * w.vHalo)) / (20 * (hbar * cLight ^ 2)) := by
    ring1
  have hsmall : |phase w v y| ≤ Real.pi / 10 := by
    refine hth.trans ?_
    rw [heq, div_le_iff₀ hD]
    linarith
  have hsq : phase w v y ^ 2 ≤ (Real.pi / 10) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le (phase w v y)])
      (by linarith [le_abs_self (phase w v y)])
  have hpi : Real.pi ^ 2 ≤ 3.15 ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  have hpi2 : (Real.pi / 10) ^ 2 = Real.pi ^ 2 / 100 := by ring
  have hpi3 : (Real.pi / 10) ^ 2 ≤ 0.1 := by
    rw [hpi2]
    norm_num at hpi ⊢
    linarith
  have hc : 1 - phase w v y ^ 2 / 2 ≤ Real.cos (phase w v y) :=
    Real.one_sub_sq_div_two_le_cos
  have hfin : (0.95 : ℝ) ≤ 1 - phase w v y ^ 2 / 2 := by
    have h3 := hsq.trans hpi3
    norm_num at h3 ⊢
    linarith
  exact hfin.trans hc

/-- The velocity-averaged wave. -/
def meanWave (w : World) {ι : Type} [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space) (y : Space) : ℂ :=
  ∑ a, (P a : ℂ) * planeWave w (vel a) y

/-- Step 2: the averaged wave stays large within 5 pc. -/
theorem mean_large (w : World) (hw : kpc / 10 ≤ deBroglie w)
    {ι : Type} [Fintype ι] (P : ι → ℝ) (vel : ι → Space)
    (hP : ∀ a, 0 ≤ P a) (h1 : ∑ a, P a = 1) (hv : ∀ a, ‖vel a‖ ≤ w.vHalo)
    (y : Space) (hy : ‖y‖ ≤ kpc / 200) :
    (0.95 : ℝ) ≤ ‖meanWave w P vel y‖ := by
  have hre : (meanWave w P vel y).re =
      ∑ a, P a * Real.cos (phase w (vel a) y) := by
    unfold meanWave
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Complex.re_ofReal_mul]
    unfold planeWave
    rw [Complex.exp_ofReal_mul_I_re]
  have hge : (0.95 : ℝ) ≤ ∑ a, P a * Real.cos (phase w (vel a) y) := by
    calc (0.95 : ℝ) = ∑ a, P a * 0.95 := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ ∑ a, P a * Real.cos (phase w (vel a) y) :=
        Finset.sum_le_sum (fun a _ =>
          mul_le_mul_of_nonneg_left (cos_large w hw (vel a) y (hv a) hy) (hP a))
  rw [← hre] at hge
  exact hge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem norm_planeWave (w : World) (v x : Space) : ‖planeWave w v x‖ = 1 := by
  unfold planeWave
  exact Complex.norm_exp_ofReal_mul_I _

theorem planeWave_shift (w : World) (v x c : Space) :
    planeWave w v x = planeWave w v c * planeWave w v (x - c) := by
  have h : phase w v x = phase w v c + phase w v (x - c) := by
    unfold phase
    rw [inner_sub_right]
    ring
  unfold planeWave
  rw [h, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Step 3: integer spin makes every exchange sign equal to 1. -/
theorem exchangeSign_boson (w : World) (hb : Even w.twiceSpin)
    {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    exchangeSign w σ = 1 := by
  obtain ⟨k, hk⟩ := hb
  unfold exchangeSign
  rw [hk, pow_add, ← mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Amplitude measured from the centre `c`, without exchange signs. -/
def shifted (w : World) {α ι : Type} [Fintype α] [DecidableEq α]
    (vel : ι → Space) (x : α → Space) (c : Space) (m : α → ι) : ℂ :=
  ∑ σ : Equiv.Perm α, ∏ i, planeWave w (vel (m i)) (x (σ i) - c)

theorem amplitude_norm (w : World) (hb : Even w.twiceSpin)
    {α ι : Type} [Fintype α] [DecidableEq α]
    (vel : ι → Space) (m : α → ι) (x : α → Space) (c : Space) :
    ‖amplitude w vel m x‖ = ‖shifted w vel x c m‖ := by
  have h : amplitude w vel m x =
      (∏ i, planeWave w (vel (m i)) c) * shifted w vel x c m := by
    unfold amplitude shifted
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [exchangeSign_boson w hb σ, one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact planeWave_shift w _ _ _
  have h1 : ∏ i, ‖planeWave w (vel (m i)) c‖ = 1 :=
    Finset.prod_eq_one (fun i _ => norm_planeWave w _ _)
  rw [h, norm_mul, norm_prod, h1, one_mul]

/-- Step 4: every exchange term has the same average. -/
theorem average_shifted (w : World) {α ι : Type} [Fintype α] [DecidableEq α]
    [Fintype ι] (P : ι → ℝ) (vel : ι → Space) (x : α → Space) (c : Space) :
    ∑ m : α → ι, ((∏ i, P (m i) : ℝ) : ℂ) * shifted w vel x c m =
      ((Fintype.card α).factorial : ℂ) * ∏ i, meanWave w P vel (x i - c) := by
  have h : ∀ σ : Equiv.Perm α,
      ∑ m : α → ι, ((∏ i, P (m i) : ℝ) : ℂ) *
        ∏ i, planeWave w (vel (m i)) (x (σ i) - c) =
      ∏ i, meanWave w P vel (x i - c) := by
    intro σ
    have h1 : ∏ i, meanWave w P vel (x i - c) =
        ∏ i, meanWave w P vel (x (σ i) - c) :=
      (Equiv.prod_comp σ (fun i => meanWave w P vel (x i - c))).symm
    rw [h1]
    unfold meanWave
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
  calc ∑ m : α → ι, ((∏ i, P (m i) : ℝ) : ℂ) * shifted w vel x c m
      = ∑ m : α → ι, ∑ σ : Equiv.Perm α, ((∏ i, P (m i) : ℝ) : ℂ) *
          ∏ i, planeWave w (vel (m i)) (x (σ i) - c) :=
        Finset.sum_congr rfl (fun m _ => by
          unfold shifted
          rw [Finset.mul_sum])
    _ = ∑ σ : Equiv.Perm α, ∑ m : α → ι, ((∏ i, P (m i) : ℝ) : ℂ) *
          ∏ i, planeWave w (vel (m i)) (x (σ i) - c) := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm α, ∏ i, meanWave w P vel (x i - c) :=
        Finset.sum_congr rfl (fun σ _ => h σ)
    _ = ((Fintype.card α).factorial : ℂ) * ∏ i, meanWave w P vel (x i - c) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- The squared mean is at most the mean square. -/
theorem jensen {κ : Type} [Fintype κ] (p b : κ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1) :
    (∑ k, p k * b k) ^ 2 ≤ ∑ k, p k * b k ^ 2 := by
  have e : ∀ μ : ℝ, ∑ k, p k * (b k - μ) ^ 2 =
      ∑ k, p k * b k ^ 2 - 2 * μ * ∑ k, p k * b k + μ ^ 2 * ∑ k, p k := by
    intro μ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hn : ∀ μ : ℝ, 0 ≤ ∑ k, p k * (b k - μ) ^ 2 := fun μ =>
    Finset.sum_nonneg (fun k _ => mul_nonneg (hp k) (sq_nonneg _))
  have h := hn (∑ k, p k * b k)
  rw [e, h1] at h
  nlinarith [h]

/-- A product of real factors, each at least `r`, is at least the product
    of copies of `r`. -/
theorem prod_lower {α : Type} [DecidableEq α] (s : Finset α) (r : ℝ) (hr : 0 ≤ r)
    (f : α → ℝ) (h : ∀ i, r ≤ f i) :
    ∏ _i ∈ s, r ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h a) ih (Finset.prod_nonneg (fun _ _ => hr)) (hr.trans (h a))

/-- Step 5: the crowding bound for identical bosons. -/
theorem crowd_bound (w : World) (hb : Even w.twiceSpin)
    {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space)
    (hP : ∀ a, 0 ≤ P a) (h1 : ∑ a, P a = 1) (x : α → Space) (c : Space)
    (hm : ∀ i, (0.95 : ℝ) ≤ ‖meanWave w P vel (x i - c)‖) :
    ((Fintype.card α).factorial : ℝ) * 0.9 ^ (Fintype.card α) ≤
      jointDensity w P vel x := by
  have hfac : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hpP : ∀ m : α → ι, 0 ≤ ∏ i, P (m i) :=
    fun m => Finset.prod_nonneg (fun i _ => hP _)
  have hsum : ∑ m : α → ι, ∏ i, P (m i) = 1 := by
    have h : ∏ _i : α, ∑ a, P a = ∑ m : α → ι, ∏ i, P (m i) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [← h]
    simp [h1]
  have hJ : (∑ m : α → ι, (∏ i, P (m i)) * ‖shifted w vel x c m‖) ^ 2 ≤
      ∑ m : α → ι, (∏ i, P (m i)) * ‖shifted w vel x c m‖ ^ 2 :=
    jensen (fun m : α → ι => ∏ i, P (m i))
      (fun m => ‖shifted w vel x c m‖) hpP hsum
  have hN : ‖∑ m : α → ι, ((∏ i, P (m i) : ℝ) : ℂ) * shifted w vel x c m‖ ≤
      ∑ m : α → ι, (∏ i, P (m i)) * ‖shifted w vel x c m‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun m _ => ?_)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpP m)]
  rw [average_shifted, norm_mul, Complex.norm_natCast, norm_prod] at hN
  have hprod : (0.95 : ℝ) ^ (Fintype.card α) ≤
      ∏ i, ‖meanWave w P vel (x i - c)‖ := by
    calc (0.95 : ℝ) ^ (Fintype.card α) = ∏ _i : α, (0.95 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i, ‖meanWave w P vel (x i - c)‖ :=
          prod_lower Finset.univ (0.95 : ℝ) (by norm_num)
            (fun i => ‖meanWave w P vel (x i - c)‖) hm
  have hjd : jointDensity w P vel x =
      (∑ m : α → ι, (∏ i, P (m i)) * ‖shifted w vel x c m‖ ^ 2) /
        ((Fintype.card α).factorial : ℝ) := by
    unfold jointDensity
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [amplitude_norm w hb vel m x c, mul_div_assoc]
  rw [hjd, le_div_iff₀ hfac]
  have hq := (mul_le_mul_of_nonneg_left hprod hfac.le).trans hN
  have hq0 : (0 : ℝ) ≤ ((Fintype.card α).factorial : ℝ) * 0.95 ^ (Fintype.card α) :=
    mul_nonneg hfac.le (pow_nonneg (by norm_num) _)
  have hsq := pow_le_pow_left₀ hq0 hq 2
  have h9 : (0.9 : ℝ) ^ (Fintype.card α) ≤ ((0.95 : ℝ) ^ (Fintype.card α)) ^ 2 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hr : ∀ a b : ℝ, a * b ^ 2 * a = (a * b) ^ 2 := fun a b => by ring
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h9 hfac.le) hfac.le
  exact (hstep.trans (le_of_eq (hr _ _))).trans (hsq.trans hJ)

theorem jointDensity_nonneg (w : World) {α ι : Type} [Fintype α] [DecidableEq α]
    [Fintype ι] (P : ι → ℝ) (vel : ι → Space) (hP : ∀ a, 0 ≤ P a)
    (x : α → Space) : 0 ≤ jointDensity w P vel x := by
  unfold jointDensity
  exact Finset.sum_nonneg (fun m _ =>
    mul_nonneg (Finset.prod_nonneg (fun i _ => hP _))
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))

/-- Step 6: all of dark matter is the species, so the bound holds for it. -/
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨hb, hf, _, hl, _⟩ := h
  unfold Result
  intro ι inst P vel hP h1 hv n x c hx
  have hmean : ∀ i, (0.95 : ℝ) ≤ ‖meanWave w P vel (x i - c)‖ := fun i =>
    mean_large w hl P vel hP h1 hv _ (by rw [← dist_eq_norm]; exact hx i)
  have hU := crowd_bound w hb P vel hP h1
    (fun i : ↥(Finset.univ : Finset (Fin n)) => x i) c (fun i => hmean i)
  have hcard : Fintype.card ↥(Finset.univ : Finset (Fin n)) = n := by simp
  rw [hcard] at hU
  refine hU.trans ?_
  have hnon : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      0 ≤ crowdTerm w P vel x S := by
    intro S _
    unfold crowdTerm
    exact mul_nonneg (mul_nonneg (pow_nonneg w.fraction_nonneg _)
      (pow_nonneg (sub_nonneg.2 w.fraction_le_one) _))
      (jointDensity_nonneg w P vel hP _)
  have hs := Finset.single_le_sum hnon
    (Finset.mem_univ (Finset.univ : Finset (Fin n)))
  have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
  have ht : crowdTerm w P vel x Finset.univ =
      jointDensity w P vel
        (fun i : ↥(Finset.univ : Finset (Fin n)) => x i) := by
    unfold crowdTerm
    rw [hf, hc, one_pow, sub_self, Nat.sub_self, pow_zero, one_mul, one_mul]
  unfold crowding
  exact (le_of_eq ht.symm).trans hs

/-- For spin 1/2 the exchange signs cancel. -/
theorem sum_sign_zero (w : World) (ho : w.twiceSpin = 1)
    {α : Type} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ∑ σ : Equiv.Perm α, exchangeSign w σ = 0 := by
  have h : ∑ σ : Equiv.Perm α, exchangeSign w σ =
      -∑ σ : Equiv.Perm α, exchangeSign w σ := by
    calc ∑ σ : Equiv.Perm α, exchangeSign w σ
        = ∑ σ : Equiv.Perm α, exchangeSign w (Equiv.swap a b * σ) :=
          (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))
            (fun σ => exchangeSign w σ)).symm
      _ = ∑ σ : Equiv.Perm α, -exchangeSign w σ :=
          Finset.sum_congr rfl (fun σ _ => by
            unfold exchangeSign
            simp only [ho, pow_one, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
            simp)
      _ = -∑ σ : Equiv.Perm α, exchangeSign w σ := by
          rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ σ : Equiv.Perm α, exchangeSign w σ = 0 := by
    linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Spin 1/2 particles are never found together at one point. -/
theorem jointDensity_fermion_zero (w : World) (ho : w.twiceSpin = 1)
    {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space) (y : Space) (a b : α) (hab : a ≠ b) :
    jointDensity w P vel (fun _ : α => y) = 0 := by
  unfold jointDensity
  refine Finset.sum_eq_zero (fun m _ => ?_)
  have hA : amplitude w vel m (fun _ : α => y) = 0 := by
    show ∑ σ : Equiv.Perm α, exchangeSign w σ *
      ∏ i, planeWave w (vel (m i)) y = 0
    rw [← Finset.sum_mul, sum_sign_zero w ho a b hab, zero_mul]
  rw [hA]
  simp

theorem fermion_fails (w : World) (ho : w.twiceSpin = 1) (hf : w.fraction = 1) :
    ¬ Result w := by
  intro h
  unfold Result at h
  have h2 := h Unit (fun _ => (1 : ℝ)) (fun _ => (0 : Space))
    (fun _ => zero_le_one) (by simp)
    (fun _ => by
      show ‖(0 : Space)‖ ≤ w.vHalo
      rw [norm_zero]
      exact w.vHalo_pos.le)
    2 (fun _ => (0 : Space)) 0
    (fun _ => by
      show dist (0 : Space) 0 ≤ kpc / 200
      rw [dist_self]
      linarith [kpc_pos])
  have hz : crowding w (fun _ : Unit => (1 : ℝ)) (fun _ => (0 : Space))
      (fun _ : Fin 2 => (0 : Space)) = 0 := by
    unfold crowding
    refine Finset.sum_eq_zero (fun S _ => ?_)
    unfold crowdTerm
    by_cases hS : S = Finset.univ
    · subst hS
      have hab : (⟨0, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin 2))) ≠
          ⟨1, Finset.mem_univ _⟩ := by
        intro he
        have he' : (0 : Fin 2) = 1 := congrArg Subtype.val he
        exact absurd he' (by decide)
      exact mul_eq_zero_of_right _
        (jointDensity_fermion_zero w ho _ _ (0 : Space) _ _ hab)
    · have hlt : S.card < (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS)
      have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
      have hne : 2 - S.card ≠ 0 := by omega
      rw [hf, sub_self, zero_pow hne, mul_zero, zero_mul]
  have h3 := h2.trans (le_of_eq hz)
  norm_num [Nat.factorial] at h3

/-- A spin 1/2 particle with the same mass, speed and fraction as an allowed
    boson violates the result. -/
theorem needs : ∃ w, ¬ Result w :=
  ⟨⟨1, 1e-22, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩, fermion_fails _ rfl rfl⟩
