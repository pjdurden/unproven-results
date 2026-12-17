-- @@ Hyp
open Matrix
open scoped ComplexOrder

/-! A finite-dimensional model of black-hole formation and evaporation.
The Hilbert space `ℂ^n` is the space of asymptotic states: the matter that
falls in is described by a density matrix before collapse. After complete
evaporation, the outgoing radiation is described by a density matrix on the
same space. The process of collapse plus evaporation is a linear map `evap`
on density matrices, the "superscattering" operator in Hawking's terms.
The only modelling assumptions are linearity, trace preservation
(probability conservation) and positivity preservation. Unitary evolution
`ρ ↦ U ρ U†` is allowed, and so is non-unitary evolution. -/

/-- Density matrix `|ψ⟩⟨ψ|` of a pure state `ψ`. -/
def pureState {n : ℕ} (ψ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  vecMulVec ψ (star ψ)

/-- Purity `Tr(ρ²)`. For a normalised density matrix this is `1` exactly when
the state is pure, and less than `1` when it is mixed. -/
def purity {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (ρ * ρ).trace.re

structure World : Type where
  /-- dimension of the asymptotic Hilbert space -/
  n : ℕ
  /-- map from the state of the infalling matter to the state of the final radiation -/
  evap : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ
  /-- probability conservation -/
  trace_pres : ∀ ρ, (evap ρ).trace = ρ.trace
  /-- physical states are sent to physical states -/
  pos_pres : ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → (evap ρ).PosSemidef

/-- The claim that black holes destroy information: evaporation sends some
normalised pure state to a mixed state, so evolution is not unitary. -/
def Hypothesis (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ purity (w.evap (pureState ψ)) < 1

/-! ### Witnesses -/

/-- Complete depolarisation on a qubit: `ρ ↦ Tr(ρ) · I/2`. -/
def depol : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ := diagonal (fun _ => ρ.trace * ((1/2 : ℝ) : ℂ))
  map_add' A B := by
    ext i j
    by_cases h : i = j <;> simp [h, trace_add, add_mul]
  map_smul' a A := by
    ext i j
    by_cases h : i = j <;> simp [h, trace_smul, mul_assoc]

theorem depol_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depol ρ = diagonal (fun _ => ρ.trace * ((1/2 : ℝ) : ℂ)) := rfl

theorem depol_trace (ρ : Matrix (Fin 2) (Fin 2) ℂ) : (depol ρ).trace = ρ.trace := by
  rw [depol_apply, trace_diagonal, Fin.sum_univ_two]
  push_cast
  ring

theorem depol_pos (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) :
    (depol ρ).PosSemidef := by
  rw [depol_apply]
  exact posSemidef_diagonal_iff.mpr fun _ =>
    mul_nonneg hρ.trace_nonneg (Complex.zero_le_real.mpr (by norm_num))

/-- A world in which the evaporation is maximally information-destroying. -/
def evapWorld : World where
  n := 2
  evap := depol
  trace_pres := depol_trace
  pos_pres := depol_pos

/-- A world with trivially unitary evolution. -/
def unitaryWorld : World where
  n := 1
  evap := LinearMap.id
  trace_pres := fun _ => rfl
  pos_pres := fun _ h => h

def e0 : Fin 2 → ℂ := ![1, 0]

theorem purity_one (ψ : Fin 1 → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    purity (pureState ψ) = 1 := by
  have h1 : star (ψ 0) * ψ 0 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_one, Pi.star_apply] using h
  have hP : pureState ψ = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.one_apply_eq]
    show ψ 0 * star (ψ 0) = 1
    rw [mul_comm]
    exact h1
  unfold purity
  rw [hP, Matrix.one_mul, Matrix.trace_one]
  simp

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨evapWorld, ?_⟩
  unfold Hypothesis
  refine ⟨e0, ?_, ?_⟩
  · show star e0 ⬝ᵥ e0 = 1
    simp [e0, dotProduct, Fin.sum_univ_two]
  · show purity (depol (pureState e0)) < 1
    have ht : (pureState e0).trace = 1 := by
      rw [Matrix.trace_fin_two]
      show e0 0 * star (e0 0) + e0 1 * star (e0 1) = 1
      simp [e0]
    have key : (depol (pureState e0) * depol (pureState e0)).trace = ((1/2 : ℝ) : ℂ) := by
      rw [depol_apply, ht, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]
      push_cast
      ring
    unfold purity
    rw [key, Complex.ofReal_re]
    norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  unfold Hypothesis at h
  obtain ⟨ψ, hψ, hlt⟩ := h
  have h1 : purity (pureState (ψ : Fin 1 → ℂ)) = 1 := purity_one ψ hψ
  have h2 : purity (unitaryWorld.evap (pureState ψ)) = 1 := h1
  linarith

-- @@ Stmt
open Matrix
open scoped ComplexOrder

/-- Any linear map that exactly recovers every infalling density matrix from the
final radiation must send some physical (positive semidefinite) state to a
non-positive matrix. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ, R (w.evap ρ) = ρ) →
      ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ ¬ (R ρ).PosSemidef

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem re_nonneg_of {z : ℂ} (h : 0 ≤ z) : 0 ≤ z.re := by
  have := (Complex.le_def.mp h).1
  simpa using this

theorem im_zero_of {z : ℂ} (h : 0 ≤ z) : z.im = 0 := by
  have := (Complex.le_def.mp h).2
  simpa using this.symm

theorem eq_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simp only [Complex.ofReal_im]
    exact im_zero_of h

theorem smul_mulVec' {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by
  funext a
  show ∑ j, (c • M) a j * v j = c * ∑ j, M a j * v j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

theorem psd_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (x : Fin n → ℂ) : 0 ≤ star x ⬝ᵥ (M *ᵥ x) :=
  (posSemidef_iff_dotProduct_mulVec.mp hM).2 x

theorem star_dot {n : ℕ} (u v : Fin n → ℂ) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem adj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (x y : Fin n → ℂ) : star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]

theorem herm_swap {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (x y : Fin n → ℂ) : star y ⬝ᵥ (M *ᵥ x) = star (star x ⬝ᵥ (M *ᵥ y)) := by
  rw [star_dot, adj hM]

theorem dot_e {n : ℕ} (i : Fin n) (v : Fin n → ℂ) :
    star (Pi.single i (1:ℂ) : Fin n → ℂ) ⬝ᵥ v = v i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem dot_single {n : ℕ} (v : Fin n → ℂ) (j : Fin n) :
    v ⬝ᵥ (Pi.single j (1:ℂ) : Fin n → ℂ) = v j := by
  rw [dotProduct, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem mulVec_e {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) :
    (M *ᵥ (Pi.single i (1:ℂ) : Fin n → ℂ)) k = M k i := by
  show (fun j => M k j) ⬝ᵥ (Pi.single i (1:ℂ) : Fin n → ℂ) = M k i
  exact dot_single _ i

theorem P_mulVec {n : ℕ} (ψ y : Fin n → ℂ) :
    pureState ψ *ᵥ y = (star ψ ⬝ᵥ y) • ψ := by
  funext a
  show ∑ j, vecMulVec ψ (star ψ) a j * y j = (star ψ ⬝ᵥ y) * ψ a
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.vecMulVec_apply]
  ring

theorem trace_pure {n : ℕ} (u : Fin n → ℂ) : (pureState u).trace = star u ⬝ᵥ u := by
  show ∑ i, vecMulVec u (star u) i i = ∑ i, star u i * u i
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.vecMulVec_apply]
  ring

theorem trace_pure_sq {n : ℕ} (u : Fin n → ℂ) :
    (pureState u * pureState u).trace = (star u ⬝ᵥ u) ^ 2 := by
  have h : pureState u * pureState u = (star u ⬝ᵥ u) • pureState u := by
    ext i j
    simp only [pureState, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [h, Matrix.trace_smul, trace_pure, smul_eq_mul, sq]

theorem expand_q {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) (s : ℂ) :
    star (x - s • y) ⬝ᵥ (M *ᵥ (x - s • y)) =
      star x ⬝ᵥ (M *ᵥ x) - s * (star x ⬝ᵥ (M *ᵥ y)) - star s * (star y ⬝ᵥ (M *ᵥ x))
        + star s * s * (star y ⬝ᵥ (M *ᵥ y)) := by
  simp only [star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Cauchy-Schwarz for the semi-inner product defined by a positive semidefinite matrix. -/
theorem cs {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) (x y : Fin n → ℂ) :
    Complex.normSq (star x ⬝ᵥ (M *ᵥ y)) ≤
      (star x ⬝ᵥ (M *ᵥ x)).re * (star y ⬝ᵥ (M *ᵥ y)).re := by
  have hsw : star y ⬝ᵥ (M *ᵥ x) = star (star x ⬝ᵥ (M *ᵥ y)) := herm_swap hM.isHermitian x y
  have hx0' := re_nonneg_of (psd_nonneg hM x)
  have hy0' := re_nonneg_of (psd_nonneg hM y)
  obtain ⟨X, hX⟩ : ∃ X, star x ⬝ᵥ (M *ᵥ x) = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, star y ⬝ᵥ (M *ᵥ y) = Y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, star x ⬝ᵥ (M *ᵥ y) = b := ⟨_, rfl⟩
  rw [hb] at hsw
  rw [hX] at hx0'
  rw [hY] at hy0'
  rw [hX, hY, hb]
  have key : ∀ t : ℝ, 0 ≤ (Complex.normSq b * Y.re) * (t * t)
      + (-2 * Complex.normSq b) * t + X.re := by
    intro t
    have h0 := re_nonneg_of (psd_nonneg hM (x - ((t:ℂ) * star b) • y))
    rw [expand_q, hX, hY, hb, hsw] at h0
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, map_mul, Complex.conj_ofReal, Complex.conj_conj] at h0
    rw [Complex.normSq_apply]
    nlinarith [h0]
  have hd : discrim (Complex.normSq b * Y.re) (-2 * Complex.normSq b) X.re ≤ 0 :=
    discrim_le_zero (fun t => by have := key t; nlinarith [this])
  unfold discrim at hd
  have hN0 := Complex.normSq_nonneg b
  by_contra hcon
  push_neg at hcon
  have hpos : 0 < Complex.normSq b := lt_of_le_of_lt (mul_nonneg hx0' hy0') hcon
  nlinarith [mul_pos hpos (sub_pos.mpr hcon)]

theorem nonneg_aux (ar Yr : ℝ) (b : ℂ) (h : Complex.normSq b ≤ ar * Yr) :
    0 ≤ (ar:ℂ) • (Yr:ℂ) - b • star b := by
  have e : (ar:ℂ) • (Yr:ℂ) - b • star b = ((ar * Yr - Complex.normSq b : ℝ) : ℂ) := by
    rw [smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.mul_conj]
    push_cast
    ring
  rw [e]
  exact Complex.zero_le_real.mpr (by linarith)

/-- A positive semidefinite matrix lying below a multiple of a pure state is a
multiple of that pure state. -/
theorem rank_one_of_le {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ} {ψ : Fin n → ℂ} (k : ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hsum : M + N = k • pureState ψ) : ∃ c : ℂ, M = c • pureState ψ := by
  have hperp : ∀ y : Fin n → ℂ, star ψ ⬝ᵥ y = 0 → M *ᵥ y = 0 := by
    intro y hy
    have h0 : (M + N) *ᵥ y = 0 := by
      rw [hsum, smul_mulVec', P_mulVec, hy, zero_smul, smul_zero]
    rw [Matrix.add_mulVec] at h0
    have hq : star y ⬝ᵥ (M *ᵥ y) + star y ⬝ᵥ (N *ᵥ y) = 0 := by
      rw [← dotProduct_add, h0, dotProduct_zero]
    have hneg : star y ⬝ᵥ (M *ᵥ y) = -(star y ⬝ᵥ (N *ᵥ y)) := eq_neg_of_add_eq_zero_left hq
    have hqM : star y ⬝ᵥ (M *ᵥ y) = 0 :=
      le_antisymm (by rw [hneg]; exact neg_nonpos.mpr (psd_nonneg hN y)) (psd_nonneg hM y)
    funext k'
    have hc := cs hM (Pi.single k' (1:ℂ)) y
    rw [hqM, Complex.zero_re, mul_zero] at hc
    have h1 : Complex.normSq (star (Pi.single k' (1:ℂ) : Fin n → ℂ) ⬝ᵥ (M *ᵥ y)) = 0 :=
      le_antisymm hc (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_zero, dot_e] at h1
    rw [Pi.zero_apply]
    exact h1
  have hcol : ∀ j : Fin n, M *ᵥ (Pi.single j (1:ℂ) : Fin n → ℂ) = star (ψ j) • (M *ᵥ ψ) := by
    intro j
    have hy : star ψ ⬝ᵥ ((Pi.single j (1:ℂ) : Fin n → ℂ) - star (ψ j) • ψ) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hψ, dot_single]
      simp
    have h2 := hperp _ hy
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h2
    exact h2
  have hent : ∀ a b, M a b = star (ψ b) * (M *ᵥ ψ) a := by
    intro a b
    have h3 := congrFun (hcol b) a
    rw [mulVec_e, Pi.smul_apply, smul_eq_mul] at h3
    exact h3
  have hH := hM.isHermitian
  have hent2 : ∀ a b, M a b = ψ a * star ((M *ᵥ ψ) b) := by
    intro a b
    rw [← hH.apply a b, hent b a, star_mul', star_star]
  have hv : ∀ a, (M *ᵥ ψ) a = ψ a * (star (M *ᵥ ψ) ⬝ᵥ ψ) := by
    intro a
    have e : (M *ᵥ ψ) a = ∑ j, M a j * ψ j := rfl
    rw [e, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hent2 a j, Pi.star_apply]
    ring
  refine ⟨star (M *ᵥ ψ) ⬝ᵥ ψ, ?_⟩
  ext a b
  rw [hent a b, hv a, Matrix.smul_apply, pureState, Matrix.vecMulVec_apply, smul_eq_mul,
    Pi.star_apply]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨ψ, hψ, hpur⟩ := hH
  unfold Result
  intro R hR
  by_contra hcon
  push_neg at hcon
  have hinj : Function.Injective w.evap := fun a b h => by
    have := congrArg R h
    rwa [hR, hR] at this
  have hsurj : Function.Surjective w.evap := LinearMap.injective_iff_surjective.mp hinj
  have hright : ∀ ρ, w.evap (R ρ) = ρ := fun ρ => by
    obtain ⟨τ, rfl⟩ := hsurj ρ
    rw [hR]
  obtain ⟨σ, hσdef⟩ : ∃ σ, w.evap (pureState ψ) = σ := ⟨_, rfl⟩
  rw [hσdef] at hpur
  have hσ : σ.PosSemidef := by
    rw [← hσdef]
    exact w.pos_pres _ (posSemidef_vecMulVec_self_star ψ)
  have hσH := hσ.isHermitian
  have htrσ : σ.trace = 1 := by rw [← hσdef, w.trace_pres, trace_pure, hψ]
  have hRσ : R σ = pureState ψ := by rw [← hσdef, hR]
  have hsum : ∑ i, σ i i ≠ 0 := by
    have e : ∑ i, σ i i = σ.trace := rfl
    rw [e, htrσ]
    exact one_ne_zero
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hqe : star (Pi.single i (1:ℂ) : Fin w.n → ℂ) ⬝ᵥ (σ *ᵥ Pi.single i (1:ℂ)) = σ i i := by
    rw [dot_e, mulVec_e]
  have hai : 0 ≤ σ i i := by
    rw [← hqe]
    exact psd_nonneg hσ _
  obtain ⟨ar, har⟩ : ∃ ar : ℝ, σ i i = (ar : ℂ) := ⟨_, eq_re_of_nonneg hai⟩
  obtain ⟨u, hu⟩ : ∃ u, σ *ᵥ (Pi.single i (1:ℂ) : Fin w.n → ℂ) = u := ⟨_, rfl⟩
  have hui : u i = σ i i := by rw [← hu, mulVec_e]
  have hA : (pureState u).PosSemidef := posSemidef_vecMulVec_self_star u
  have hB : ((ar:ℂ) • σ - pureState u).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun y => ?_⟩
    · show ((ar:ℂ) • σ - pureState u)ᴴ = (ar:ℂ) • σ - pureState u
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hσH.eq, hA.isHermitian.eq,
        Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.sub_mulVec, smul_mulVec', P_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, ← hu, adj hσH, herm_swap hσH (Pi.single i (1:ℂ)) y,
        eq_re_of_nonneg (psd_nonneg hσ y)]
      have hcs := cs hσ (Pi.single i (1:ℂ)) y
      rw [hqe, har, Complex.ofReal_re] at hcs
      exact nonneg_aux ar _ _ hcs
  have hRA := hcon _ hA
  have hRB := hcon _ hB
  have hsumR : R (pureState u) + R ((ar:ℂ) • σ - pureState u) = (ar:ℂ) • pureState ψ := by
    rw [← map_add, show pureState u + ((ar:ℂ) • σ - pureState u) = (ar:ℂ) • σ by abel,
      map_smul, hRσ]
  obtain ⟨c, hc⟩ := rank_one_of_le (ar:ℂ) hψ hRA hRB hsumR
  have hAσ : pureState u = c • σ := by
    rw [← hright (pureState u), hc, map_smul, hσdef]
  have hcs : c = star u ⬝ᵥ u := by
    have h1 := congrArg Matrix.trace hAσ
    rw [trace_pure, Matrix.trace_smul, htrσ, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hAσ i) i
    rw [h0, zero_smul, Matrix.zero_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      mul_eq_zero] at h1
    rcases h1 with h | h
    · exact hi (by rw [← hui]; exact h)
    · exact hi (by rw [← hui]; exact star_eq_zero.mp h)
  have hsq : (pureState u * pureState u).trace = ((c • σ) * (c • σ)).trace := by rw [hAσ]
  rw [trace_pure_sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← hcs] at hsq
  have hT : (σ * σ).trace = 1 := by
    have h1 : c * c * (σ * σ).trace = c * c * 1 := by
      rw [← hsq]
      ring
    exact mul_left_cancel₀ (mul_ne_zero hc0 hc0) h1
  unfold purity at hpur
  rw [hT, Complex.one_re] at hpur
  exact lt_irrefl _ hpur

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, fun h => ?_⟩
  obtain ⟨ρ, hρ, hn⟩ := h LinearMap.id (fun ρ => rfl)
  exact hn hρ
