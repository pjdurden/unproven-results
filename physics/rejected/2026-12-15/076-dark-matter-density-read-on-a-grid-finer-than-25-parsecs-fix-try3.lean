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
/-- Positions (metres) and velocities (m/s), as three Cartesian components. -/
abbrev Vec : Type := Fin 3 → ℝ

/-- Dot product. -/
def dot (u x : Vec) : ℝ := ∑ i, u i * x i

/-- Length of a velocity vector. -/
def speed (v : Vec) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- m / hbar in SI units, with m = massEV * eV / c^2. A particle of velocity
    `v` has wave vector `kap w * v`. -/
def kap (w : World) : ℝ := w.massEV * eV / cLight ^ 2 / hbar

/-- Phase m v·x / hbar of a matter wave with velocity `v` at position `x`. -/
def phase (w : World) (v x : Vec) : ℝ := kap w * dot v x

/-- Matter wave of velocity `v` at position `x`. -/
def planeWave (w : World) (v x : Vec) : ℂ :=
  Complex.exp ((phase w v x : ℂ) * Complex.I)

/-- The state of the species at one instant: finitely many velocities, none
    faster than the halo speed, and finitely many independent wave functions
    (one for a pure condensate, several for mixed states or several field
    components), each with arbitrary complex amplitudes. -/
structure Snapshot (w : World) : Type where
  streams : ℕ
  vel : Fin streams → Vec
  vel_le : ∀ j, speed (vel j) ≤ w.vHalo
  parts : ℕ
  amp : Fin parts → Fin streams → ℂ

/-- The wave function number `s` of a snapshot. -/
def wave (w : World) (h : Snapshot w) (s : Fin h.parts) (x : Vec) : ℂ :=
  ∑ j, h.amp s j * planeWave w (h.vel j) x

/-- Density profile of the species: sum of the squared moduli. -/
def waveDensity (w : World) (h : Snapshot w) (x : Vec) : ℝ :=
  ∑ s, ‖wave w h s x‖ ^ 2

/-- Total dark matter density: the species weighted by its fraction, plus the
    remaining dark matter with an arbitrary profile `other`. -/
def totalDensity (w : World) (h : Snapshot w) (other : Vec → ℝ) (x : Vec) : ℝ :=
  w.fraction * waveDensity w h x + (1 - w.fraction) * other x

/-- Point number `n` of the cubic grid with corner `c` and spacing `a`.
    Only n = 0, 1, 2, ... is used along each axis, so the grid fills one octant. -/
def gridPoint (c : Vec) (a : ℝ) (n : Fin 3 → ℕ) : Vec :=
  fun i => c i + a * (n i : ℝ)

/-- For every grid spacing below 25 parsecs: two dark matter halos whose
    densities agree at the grid points have the same density everywhere. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, 0 < a → a < kpc / 40 →
    ∀ (c : Vec) (h₁ h₂ : Snapshot w) (o₁ o₂ : Vec → ℝ),
      (∀ x, 0 ≤ o₁ x) → (∀ x, 0 ≤ o₂ x) →
      (∀ n : Fin 3 → ℕ,
        totalDensity w h₁ o₁ (gridPoint c a n) =
          totalDensity w h₂ o₂ (gridPoint c a n)) →
      ∀ x : Vec, totalDensity w h₁ o₁ x = totalDensity w h₂ o₂ x

-- @@ Proof
theorem hbar_pos : 0 < hbar := by unfold hbar; norm_num
theorem cLight_pos : 0 < cLight := by unfold cLight; norm_num
theorem eV_pos : 0 < eV := by unfold eV; norm_num
theorem kpc_pos : 0 < kpc := by unfold kpc; norm_num

theorem kap_pos (w : World) : 0 < kap w :=
  div_pos (div_pos (mul_pos w.massEV_pos eV_pos) (pow_pos cLight_pos 2)) hbar_pos

theorem deBroglie_pos (w : World) : 0 < deBroglie w :=
  div_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hbar_pos) (pow_pos cLight_pos 2))
    (mul_pos (mul_pos w.massEV_pos eV_pos) w.vHalo_pos)

/-- Wavelength times wave number is 2 pi. -/
theorem deBroglie_mul (w : World) :
    deBroglie w * (kap w * w.vHalo) = 2 * Real.pi := by
  have h1 := hbar_pos.ne'
  have h2 := cLight_pos.ne'
  have h3 := eV_pos.ne'
  have h4 := w.massEV_pos.ne'
  have h5 := w.vHalo_pos.ne'
  unfold deBroglie kap
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- The unit complex number with angle `t`. -/
def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  unfold cis
  rw [← Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

theorem cis_ne (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

theorem cis_re (t : ℝ) : (cis t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t

theorem cis_im (t : ℝ) : (cis t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t

theorem cis_conj (t : ℝ) : (starRingEnd ℂ) (cis t) = cis (-t) := by
  unfold cis
  rw [← Complex.exp_conj]
  refine congrArg Complex.exp ?_
  simp

theorem cis_inj {s t : ℝ} (hs : |s| < Real.pi) (ht : |t| < Real.pi)
    (h : cis s = cis t) : s = t := by
  have h1 : cis (s - t) = 1 := by
    have h0 : cis (s - t) * cis t = cis t := by
      rw [← cis_add, sub_add_cancel, h]
    exact mul_right_cancel₀ (cis_ne t) (by rw [h0, one_mul])
  have h2 : Real.cos (s - t) = 1 := by
    have h0 := congrArg Complex.re h1
    rw [cis_re, Complex.one_re] at h0
    exact h0
  rw [abs_lt] at hs ht
  have hlo : -(2 * Real.pi) < s - t := by linarith [hs.1, ht.2]
  have hhi : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
  have h3 := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp h2
  linarith

/-- Distinct multiplicative functions are linearly independent. -/
theorem indep {K N : Type} [AddMonoid N] (E : K → N → ℂ)
    (hE : ∀ k n m, E k (n + m) = E k n * E k m) (h0 : ∀ k, E k 0 = 1)
    (T : Finset K) :
    (∀ k ∈ T, ∀ l ∈ T, k ≠ l → ∃ m, E k m ≠ E l m) →
    ∀ D : K → ℂ, (∀ n, ∑ k ∈ T, D k * E k n = 0) → ∀ k ∈ T, D k = 0 := by
  classical
  refine Finset.induction_on T ?_ ?_
  · intro _ D _ k hk
    simp at hk
  · intro p S hp ih hsep D hD
    have key : ∀ k ∈ S, D k = 0 := by
      intro k hk
      obtain ⟨m, hm⟩ := hsep k (Finset.mem_insert_of_mem hk) p
        (Finset.mem_insert_self p S) (by rintro rfl; exact hp hk)
      have h2 : ∀ n, ∑ k ∈ S, (D k * (E k m - E p m)) * E k n = 0 := by
        intro n
        have e1 := hD (n + m)
        have e2 := hD n
        rw [Finset.sum_insert hp] at e1 e2
        have e3 : ∑ k ∈ S, (D k * (E k m - E p m)) * E k n
            = ∑ k ∈ S, D k * E k (n + m) - E p m * ∑ k ∈ S, D k * E k n := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro l _
          rw [hE l n m]
          ring
        rw [e3]
        rw [hE p n m] at e1
        linear_combination e1 - E p m * e2
      have h1 : D k * (E k m - E p m) = 0 :=
        ih (fun k hk l hl hkl => hsep k (Finset.mem_insert_of_mem hk) l
          (Finset.mem_insert_of_mem hl) hkl)
          (fun k => D k * (E k m - E p m)) h2 k hk
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hm
    have hpz : D p = 0 := by
      have e := hD 0
      have e' : ∑ l ∈ S, D l * E l 0 = 0 :=
        Finset.sum_eq_zero (fun l hl => by rw [key l hl, zero_mul])
      rw [Finset.sum_insert hp, e', h0, mul_one, add_zero] at e
      exact e
    intro k hk
    rcases Finset.mem_insert.mp hk with h | h
    · rw [h]; exact hpz
    · exact key k h

/-- Collect the terms of a sum that share the same label. -/
theorem collect {J K : Type} [Fintype J] (q : J → K) (C : J → ℂ) :
    ∃ (S : Finset K) (D : K → ℂ), (∀ k ∈ S, ∃ j, q j = k) ∧
      ∀ F : K → ℂ, ∑ j, C j * F (q j) = ∑ k ∈ S, D k * F k := by
  classical
  refine ⟨Finset.univ.image q,
    fun k => ∑ j ∈ Finset.univ.filter (fun j => q j = k), C j, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
    exact ⟨j, hj⟩
  · intro F
    refine (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image q) (g := q)
      (fun j hj => Finset.mem_image_of_mem q hj)
      (fun j => C j * F (q j))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro k _
    show _ = (∑ j ∈ Finset.univ.filter (fun j => q j = k), C j) * F k
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hk := (Finset.mem_filter.mp hj).2
    show C j * F (q j) = C j * F k
    rw [hk]

theorem dot_grid (k c : Vec) (a : ℝ) (n : Fin 3 → ℕ) :
    dot k (gridPoint c a n) = dot k c + dot k (fun i => a * (n i : ℝ)) := by
  simp only [dot, gridPoint, Fin.sum_univ_three]
  ring

theorem dot_single (k : Vec) (a : ℝ) (i : Fin 3) :
    dot k (fun j => a * ((if j = i then 1 else 0 : ℕ) : ℝ)) = k i * a := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The oscillation with wave vector `k`, read on the grid. -/
def gridChar (a : ℝ) (k : Vec) (n : Fin 3 → ℕ) : ℂ :=
  cis (dot k (fun i => a * (n i : ℝ)))

theorem gridChar_add (a : ℝ) (k : Vec) (n m : Fin 3 → ℕ) :
    gridChar a k (n + m) = gridChar a k n * gridChar a k m := by
  unfold gridChar
  rw [← cis_add]
  refine congrArg cis ?_
  simp only [dot, Fin.sum_univ_three, Pi.add_apply, Nat.cast_add]
  ring

theorem gridChar_zero (a : ℝ) (k : Vec) : gridChar a k 0 = 1 := by
  unfold gridChar
  simp [dot, cis]

/-- A sum of slow oscillations that vanishes on the grid vanishes everywhere. -/
theorem spread {J : Type} [Fintype J] (C : J → ℂ) (q : J → Vec) (a : ℝ)
    (ha : 0 < a) (c : Vec) (hq : ∀ j i, |q j i * a| < Real.pi)
    (h : ∀ n : Fin 3 → ℕ, ∑ j, C j * cis (dot (q j) (gridPoint c a n)) = 0)
    (x : Vec) : ∑ j, C j * cis (dot (q j) x) = 0 := by
  obtain ⟨S, D, hS, hF⟩ := collect q C
  have hsep : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ m, gridChar a k m ≠ gridChar a l m := by
    intro k hk l hl hkl
    obtain ⟨j, hj⟩ := hS k hk
    obtain ⟨j', hj'⟩ := hS l hl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hkl
    refine ⟨fun b => if b = i then 1 else 0, fun he => hi ?_⟩
    have he2 : cis (dot k (fun b => a * ((if b = i then 1 else 0 : ℕ) : ℝ)))
        = cis (dot l (fun b => a * ((if b = i then 1 else 0 : ℕ) : ℝ))) := he
    rw [dot_single k a i, dot_single l a i] at he2
    have b1 : |k i * a| < Real.pi := by rw [← hj]; exact hq j i
    have b2 : |l i * a| < Real.pi := by rw [← hj']; exact hq j' i
    exact mul_right_cancel₀ ha.ne' (cis_inj b1 b2 he2)
  have hzero : ∀ n : Fin 3 → ℕ,
      ∑ k ∈ S, (D k * cis (dot k c)) * gridChar a k n = 0 := by
    intro n
    have e := h n
    have e2 : ∑ j, C j * cis (dot (q j) (gridPoint c a n))
        = ∑ k ∈ S, D k * cis (dot k (gridPoint c a n)) :=
      hF (fun k => cis (dot k (gridPoint c a n)))
    have e3 : ∑ k ∈ S, (D k * cis (dot k c)) * gridChar a k n
        = ∑ k ∈ S, D k * cis (dot k (gridPoint c a n)) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold gridChar
      rw [dot_grid, cis_add, mul_assoc]
    exact e3.trans (e2.symm.trans e)
  have h1 : ∀ k ∈ S, D k * cis (dot k c) = 0 :=
    indep (gridChar a) (gridChar_add a) (gridChar_zero a) S hsep
      (fun k => D k * cis (dot k c)) hzero
  have e : ∑ j, C j * cis (dot (q j) x) = ∑ k ∈ S, D k * cis (dot k x) :=
    hF (fun k => cis (dot k x))
  refine e.trans (Finset.sum_eq_zero ?_)
  intro k hk
  have hD : D k = 0 := (mul_eq_zero.mp (h1 k hk)).resolve_right (cis_ne _)
  rw [hD, zero_mul]

/-- Coefficient of one oscillation in the density. -/
def coef {w : World} (h : Snapshot w)
    (p : Fin h.parts × Fin h.streams × Fin h.streams) : ℂ :=
  h.amp p.1 p.2.1 * (starRingEnd ℂ) (h.amp p.1 p.2.2)

/-- Wave vector of one oscillation in the density. -/
def freq (w : World) (h : Snapshot w)
    (p : Fin h.parts × Fin h.streams × Fin h.streams) : Vec :=
  fun i => kap w * (h.vel p.2.1 i - h.vel p.2.2 i)

theorem sq_norm_c (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem wave_eq (w : World) (h : Snapshot w) (s : Fin h.parts) (x : Vec) :
    wave w h s x = ∑ j, h.amp s j * cis (phase w (h.vel j) x) := rfl

theorem dot_freq (w : World) (u v x : Vec) :
    dot (fun i => kap w * (u i - v i)) x = phase w u x + -(phase w v x) := by
  simp only [phase, dot, Fin.sum_univ_three]
  ring

theorem density_expand (w : World) (h : Snapshot w) (x : Vec) :
    ((waveDensity w h x : ℝ) : ℂ)
      = ∑ p : Fin h.parts × Fin h.streams × Fin h.streams,
          coef h p * cis (dot (freq w h p) x) := by
  unfold waveDensity
  rw [Complex.ofReal_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type, sq_norm_c, wave_eq, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, cis_conj]
  show h.amp s j * cis (phase w (h.vel j) x) *
      ((starRingEnd ℂ) (h.amp s l) * cis (-(phase w (h.vel l) x)))
    = h.amp s j * (starRingEnd ℂ) (h.amp s l) *
      cis (dot (fun i => kap w * (h.vel j i - h.vel l i)) x)
  rw [dot_freq, cis_add]
  ring

theorem comp_le_speed (v : Vec) (i : Fin 3) : |v i| ≤ speed v := by
  unfold speed
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => v i ^ 2)
    (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

theorem freq_bound (w : World) (a : ℝ) (ha : 0 < a)
    (hb : kap w * w.vHalo * a * 2 < Real.pi) (u v : Vec)
    (hu : speed u ≤ w.vHalo) (hv : speed v ≤ w.vHalo) (i : Fin 3) :
    |kap w * (u i - v i) * a| < Real.pi := by
  have h1 := abs_le.mp ((comp_le_speed u i).trans hu)
  have h2 := abs_le.mp ((comp_le_speed v i).trans hv)
  have hk : 0 ≤ kap w * a := (mul_pos (kap_pos w) ha).le
  have a1 := mul_le_mul_of_nonneg_left h1.1 hk
  have a2 := mul_le_mul_of_nonneg_left h1.2 hk
  have a3 := mul_le_mul_of_nonneg_left h2.1 hk
  have a4 := mul_le_mul_of_nonneg_left h2.2 hk
  rw [abs_lt]
  constructor
  · nlinarith [a1, a2, a3, a4, hb]
  · nlinarith [a1, a2, a3, a4, hb]

theorem density_diff (w : World) (h₁ h₂ : Snapshot w) (y : Vec) :
    ∑ j : (Fin h₁.parts × Fin h₁.streams × Fin h₁.streams) ⊕
          (Fin h₂.parts × Fin h₂.streams × Fin h₂.streams),
        (Sum.elim (coef h₁) (fun p => -coef h₂ p) j : ℂ) *
          cis (dot (Sum.elim (freq w h₁) (freq w h₂) j) y)
      = ((waveDensity w h₁ y : ℝ) : ℂ) - ((waveDensity w h₂ y : ℝ) : ℂ) := by
  rw [Fintype.sum_sum_type, density_expand w h₁ y, density_expand w h₂ y]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
  ring

theorem total_eq (w : World) (hf : w.fraction = 1) (h : Snapshot w)
    (o : Vec → ℝ) (y : Vec) : totalDensity w h o y = waveDensity w h y := by
  unfold totalDensity
  rw [hf]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw a ha hak c h₁ h₂ o₁ o₂ _ _ hgrid x
  obtain ⟨_, hf, _, hl, _⟩ := hw
  have ht := total_eq w hf
  have hgrid' : ∀ n : Fin 3 → ℕ,
      waveDensity w h₁ (gridPoint c a n) = waveDensity w h₂ (gridPoint c a n) := by
    intro n
    have e := hgrid n
    rw [ht h₁ o₁, ht h₂ o₂] at e
    exact e
  rw [ht h₁ o₁, ht h₂ o₂]
  have hb : kap w * w.vHalo * a * 2 < Real.pi := by
    have e := deBroglie_mul w
    have hp : 0 < kap w * w.vHalo := mul_pos (kap_pos w) w.vHalo_pos
    have h4 : a * 4 < deBroglie w := by linarith
    have h5 := mul_lt_mul_of_pos_right h4 hp
    nlinarith [h5, e]
  have hq : ∀ (j : (Fin h₁.parts × Fin h₁.streams × Fin h₁.streams) ⊕
          (Fin h₂.parts × Fin h₂.streams × Fin h₂.streams)) (i : Fin 3),
      |Sum.elim (freq w h₁) (freq w h₂) j i * a| < Real.pi := by
    intro j i
    rcases j with p | p
    · exact freq_bound w a ha hb (h₁.vel p.2.1) (h₁.vel p.2.2)
        (h₁.vel_le _) (h₁.vel_le _) i
    · exact freq_bound w a ha hb (h₂.vel p.2.1) (h₂.vel p.2.2)
        (h₂.vel_le _) (h₂.vel_le _) i
  have e := spread (Sum.elim (coef h₁) (fun p => -coef h₂ p))
    (Sum.elim (freq w h₁) (freq w h₂)) a ha c hq
    (fun n => by rw [density_diff, hgrid' n, sub_self]) x
  rw [density_diff] at e
  exact Complex.ofReal_injective (sub_eq_zero.mp e)

/-- Velocity `s` along the first axis. -/
def axisVel (s : ℝ) : Vec := fun i => if i = 0 then s else 0

theorem speed_axis (s : ℝ) : speed (axisVel s) = |s| := by
  unfold speed
  have h : ∑ i : Fin 3, axisVel s i ^ 2 = s ^ 2 := by
    simp [axisVel, Fin.sum_univ_three]
  rw [h, Real.sqrt_sq_eq_abs]

theorem phase_axis (w : World) (s : ℝ) (x : Vec) :
    phase w (axisVel s) x = kap w * (s * x 0) := by
  have h : dot (axisVel s) x = s * x 0 := by
    simp [dot, axisVel, Fin.sum_univ_three]
  unfold phase
  rw [h]

theorem twin_vel_le (w : World) (j : Fin 2) :
    speed (if j = 0 then axisVel w.vHalo else axisVel (-w.vHalo)) ≤ w.vHalo := by
  split_ifs
  · rw [speed_axis, abs_of_pos w.vHalo_pos]
  · rw [speed_axis, abs_neg, abs_of_pos w.vHalo_pos]

/-- Two opposite streams at the halo speed with relative amplitude `r * i`. -/
def twin (w : World) (r : ℝ) : Snapshot w where
  streams := 2
  vel := fun j => if j = 0 then axisVel w.vHalo else axisVel (-w.vHalo)
  vel_le := twin_vel_le w
  parts := 1
  amp := fun _ j => if j = 0 then 1 else (r : ℂ) * Complex.I

theorem wave_twin (w : World) (r : ℝ) (s : Fin 1) (x : Vec) :
    wave w (twin w r) s x = cis (kap w * (w.vHalo * x 0))
      + ((r : ℂ) * Complex.I) * cis (-(kap w * (w.vHalo * x 0))) := by
  have hneg : kap w * (-w.vHalo * x 0) = -(kap w * (w.vHalo * x 0)) := by ring
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  show ∑ j : Fin 2, (if j = 0 then (1 : ℂ) else (r : ℂ) * Complex.I) *
      cis (phase w (if j = 0 then axisVel w.vHalo else axisVel (-w.vHalo)) x) = _
  rw [Fin.sum_univ_two, if_pos rfl, if_pos rfl, if_neg h10, if_neg h10,
    phase_axis, phase_axis, hneg, one_mul]

theorem twin_norm (r t : ℝ) :
    ‖cis t + ((r : ℂ) * Complex.I) * cis (-t)‖ ^ 2
      = (Real.cos t + r * Real.sin t) ^ 2 + (Real.sin t + r * Real.cos t) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    cis_re, cis_im, Real.cos_neg, Real.sin_neg]
  ring

theorem twin_density (w : World) (r : ℝ) (x : Vec) :
    waveDensity w (twin w r) x
      = 1 + r ^ 2 + 2 * r * Real.sin (2 * (kap w * (w.vHalo * x 0))) := by
  have h1 : waveDensity w (twin w r) x = ‖wave w (twin w r) (0 : Fin 1) x‖ ^ 2 := by
    show ∑ s : Fin 1, ‖wave w (twin w r) s x‖ ^ 2 = _
    exact Fin.sum_univ_one _
  rw [h1, wave_twin, twin_norm, Real.sin_two_mul]
  linear_combination (1 + r ^ 2) *
    Real.sin_sq_add_cos_sq (kap w * (w.vHalo * x 0))

/-- Sharpness: the property forces the species to be all of the dark matter,
    with a wavelength of at least 0.1 kpc. -/
theorem sharpness : ∀ w : World, Result w →
    w.fraction = 1 ∧ kpc / 10 ≤ deBroglie w := by
  intro w hR
  have hk := kpc_pos
  have hf : w.fraction = 1 := by
    have e : w.fraction * waveDensity w (twin w 1) (fun _ => -1)
          + (1 - w.fraction) * 0
        = w.fraction * waveDensity w (twin w 1) (fun _ => -1)
          + (1 - w.fraction) * (if (-1 : ℝ) < 0 then (1 : ℝ) else 0) := by
      refine hR (kpc / 80) (by linarith) (by linarith) (fun _ => 0)
        (twin w 1) (twin w 1) (fun _ => 0)
        (fun x => if x 0 < 0 then (1 : ℝ) else 0)
        (fun _ => le_refl 0) ?_ ?_ (fun _ => -1)
      · intro x
        show (0 : ℝ) ≤ if x 0 < 0 then (1 : ℝ) else 0
        split_ifs
        · exact zero_le_one
        · exact le_refl 0
      · intro n
        have hn : ¬ (gridPoint (fun _ => 0) (kpc / 80) n 0 < 0) := by
          have h1 : 0 ≤ kpc / 80 * (n 0 : ℝ) :=
            mul_nonneg (by linarith) (Nat.cast_nonneg _)
          have h2 : gridPoint (fun _ => 0) (kpc / 80) n 0
              = 0 + kpc / 80 * (n 0 : ℝ) := rfl
          rw [h2]
          linarith
        have h3 : (if gridPoint (fun _ => 0) (kpc / 80) n 0 < 0
            then (1 : ℝ) else 0) = 0 := if_neg hn
        show w.fraction * waveDensity w (twin w 1) (gridPoint (fun _ => 0) (kpc / 80) n)
            + (1 - w.fraction) * 0
          = w.fraction * waveDensity w (twin w 1) (gridPoint (fun _ => 0) (kpc / 80) n)
            + (1 - w.fraction) *
              (if gridPoint (fun _ => 0) (kpc / 80) n 0 < 0 then (1 : ℝ) else 0)
        rw [h3]
    rw [if_pos (by norm_num : (-1 : ℝ) < 0)] at e
    linarith
  refine ⟨hf, ?_⟩
  by_contra hcon
  have hl : deBroglie w < kpc / 10 := not_le.mp hcon
  have hD := deBroglie_pos w
  have hm := deBroglie_mul w
  have ht := total_eq w hf
  have e := hR (deBroglie w / 4) (by linarith) (by linarith) (fun _ => 0)
    (twin w 1) (twin w (-1)) (fun _ => 0) (fun _ => 0)
    (fun _ => le_refl 0) (fun _ => le_refl 0)
    (by
      intro n
      have hs : Real.sin (2 * (kap w * (w.vHalo *
          gridPoint (fun _ => 0) (deBroglie w / 4) n 0))) = 0 := by
        have h1 : 2 * (kap w * (w.vHalo *
            gridPoint (fun _ => 0) (deBroglie w / 4) n 0))
            = (n 0 : ℝ) * Real.pi := by
          show 2 * (kap w * (w.vHalo * (0 + deBroglie w / 4 * (n 0 : ℝ))))
            = (n 0 : ℝ) * Real.pi
          linear_combination ((n 0 : ℝ) / 2) * hm
        rw [h1]
        exact Real.sin_nat_mul_pi (n 0)
      rw [ht (twin w 1), ht (twin w (-1)), twin_density, twin_density, hs]
      ring)
    (fun _ => deBroglie w / 8)
  rw [ht (twin w 1), ht (twin w (-1)), twin_density, twin_density] at e
  have e2 : 1 + (1 : ℝ) ^ 2 + 2 * 1 *
        Real.sin (2 * (kap w * (w.vHalo * (deBroglie w / 8))))
      = 1 + (-1 : ℝ) ^ 2 + 2 * (-1) *
        Real.sin (2 * (kap w * (w.vHalo * (deBroglie w / 8)))) := e
  have hs2 : Real.sin (2 * (kap w * (w.vHalo * (deBroglie w / 8)))) = 1 := by
    have h1 : 2 * (kap w * (w.vHalo * (deBroglie w / 8))) = Real.pi / 2 := by
      linear_combination (1 / 4 : ℝ) * hm
    rw [h1]
    exact Real.sin_pi_div_two
  rw [hs2] at e2
  norm_num at e2

/-- A boson of mass 1 eV that is all of the dark matter. -/
def heavyWorld : World :=
  ⟨0, 1, by norm_num, 1, by norm_num, by norm_num,
    1e5, by norm_num, by norm_num [cLight]⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨heavyWorld, fun hR => ?_⟩
  have h := (sharpness heavyWorld hR).2
  have h2 : kpc / 10 ≤ 2 * Real.pi * hbar * cLight ^ 2 / (1 * eV * 1e5) := h
  unfold kpc hbar cLight eV at h2
  rw [le_div_iff₀ (by norm_num)] at h2
  nlinarith [Real.pi_gt_three, Real.pi_le_four]
