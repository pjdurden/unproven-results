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

/-- Hilbert-Schmidt overlap `Re Tr(AB)`. For two density matrices it vanishes exactly
when they have orthogonal supports, i.e. when they are perfectly distinguishable. -/
def overlap {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ := (A * B).trace.re

/-- Some pair of orthogonal (perfectly distinguishable) infalling pure states produces
radiation states with nonzero overlap (not perfectly distinguishable). -/
def Result (w : World) : Prop :=
  ∃ u v : Fin w.n → ℂ, star u ⬝ᵥ v = 0 ∧
    0 < overlap (w.evap (pureState u)) (w.evap (pureState v))

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem star_c {n : ℕ} (u : Fin n → ℂ) : star (star u ⬝ᵥ u) = star u ⬝ᵥ u := by
  show star (∑ i, star u i * u i) = ∑ i, star u i * u i
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', Pi.star_apply, star_star, mul_comm]

theorem c_real {n : ℕ} (u : Fin n → ℂ) : star u ⬝ᵥ u = (((star u ⬝ᵥ u).re : ℝ) : ℂ) := by
  have h := congrArg Complex.im (star_c u)
  have hi : (star (star u ⬝ᵥ u)).im = -(star u ⬝ᵥ u).im := rfl
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]; linarith

theorem dot_re_nonneg {n : ℕ} (u : Fin n → ℂ) : 0 ≤ (star u ⬝ᵥ u).re := by
  unfold dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hr : (star u i).re = (u i).re := rfl
  have hi : (star u i).im = -(u i).im := rfl
  rw [Complex.mul_re, hr, hi]
  nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im]

theorem trace_pureState {n : ℕ} (u : Fin n → ℂ) : (pureState u).trace = star u ⬝ᵥ u := by
  unfold pureState Matrix.trace dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, vecMulVec_apply, Pi.star_apply]
  ring

theorem pureState_psd {n : ℕ} (u : Fin n → ℂ) : (pureState u).PosSemidef := by
  have h : pureState u = (Matrix.of fun i (_ : Fin 1) => u i) *
      (Matrix.of fun i (_ : Fin 1) => u i)ᴴ := by
    ext i j
    simp [pureState, vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem pureState_mul_self {n : ℕ} (u : Fin n → ℂ) :
    pureState u * pureState u = (star u ⬝ᵥ u) • pureState u := by
  ext i j
  simp only [pureState, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem pureState_conjTranspose {n : ℕ} (u : Fin n → ℂ) : (pureState u)ᴴ = pureState u := by
  ext i j
  simp only [pureState, Matrix.conjTranspose_apply, vecMulVec_apply, Pi.star_apply,
    star_mul', star_star]
  ring

theorem pureState_mul_orth {n : ℕ} (u v : Fin n → ℂ) (h : star u ⬝ᵥ v = 0) :
    pureState u * pureState v = 0 := by
  ext i j
  simp only [pureState, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
  have e : ∑ k, u i * star (u k) * (v k * star (v j))
      = u i * (∑ k, star (u k) * v k) * star (v j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  have h' : ∑ k, star (u k) * v k = 0 := h
  rw [h', mul_zero, zero_mul]

theorem sum_cols {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k, pureState (fun i => B i k) = B * Bᴴ := by
  ext i j
  simp [Matrix.sum_apply, pureState, vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

def Bm {n : ℕ} (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (star u ⬝ᵥ u) • (1 : Matrix (Fin n) (Fin n) ℂ) - pureState u

def fvec {n : ℕ} (u : Fin n → ℂ) (k : Fin n) : Fin n → ℂ := fun i => Bm u i k

theorem fvec_orth {n : ℕ} (u : Fin n → ℂ) (k : Fin n) : star u ⬝ᵥ fvec u k = 0 := by
  have e : ∀ i, fvec u k i
      = (star u ⬝ᵥ u) * (1 : Matrix (Fin n) (Fin n) ℂ) i k - u i * star (u k) := by
    intro i
    simp only [fvec, Bm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pureState,
      vecMulVec_apply, Pi.star_apply]
  have h1 : ∑ i, star (u i) * ((star u ⬝ᵥ u) * (1 : Matrix (Fin n) (Fin n) ℂ) i k)
      = star (u k) * (star u ⬝ᵥ u) := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h2 : ∑ i, star (u i) * (u i * star (u k)) = (star u ⬝ᵥ u) * star (u k) := by
    rw [show star u ⬝ᵥ u = ∑ i, star (u i) * u i from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  show ∑ i, star u i * fvec u k i = 0
  simp only [Pi.star_apply, e, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]
  ring

theorem frame {n : ℕ} (u : Fin n → ℂ) :
    (star u ⬝ᵥ u) • pureState u + ∑ k, pureState (fvec u k)
      = ((star u ⬝ᵥ u) * (star u ⬝ᵥ u)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hB : (Bm u)ᴴ = Bm u := by
    unfold Bm
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      pureState_conjTranspose, star_c]
  have hs : ∑ k, pureState (fvec u k) = Bm u * (Bm u)ᴴ := sum_cols (Bm u)
  rw [hs, hB]
  unfold Bm
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    pureState_mul_self]
  first
    | module
    | (simp only [smul_sub, smul_add, smul_smul, neg_smul, one_smul, smul_neg]; abel)

theorem diag_im {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) (i : Fin n) :
    (X i i).im = 0 := by
  have h := congrArg Complex.im (hX.isHermitian.apply i i)
  have hi : (star (X i i)).im = -(X i i).im := rfl
  linarith

theorem minor {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) (i j : Fin n) :
    (X i j * X j i).re ≤ (X i i).re * (X j j).re := by
  have hd := (hX.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at hd
  have e00 : X.submatrix ![i, j] ![i, j] 0 0 = X i i := rfl
  have e01 : X.submatrix ![i, j] ![i, j] 0 1 = X i j := rfl
  have e10 : X.submatrix ![i, j] ![i, j] 1 0 = X j i := rfl
  have e11 : X.submatrix ![i, j] ![i, j] 1 1 = X j j := rfl
  rw [e00, e01, e10, e11] at hd
  have hre := (Complex.le_def.mp hd).1
  rw [Complex.zero_re, Complex.sub_re] at hre
  have hii := diag_im X hX i
  have hjj := diag_im X hX j
  have hm : (X i i * X j j).re = (X i i).re * (X j j).re := by
    rw [Complex.mul_re, hii, hjj]; ring
  linarith

theorem purity_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) :
    (X * X).trace.re ≤ (X.trace.re) ^ 2 := by
  have h1 : (X * X).trace.re = ∑ i, ∑ j, (X i j * X j i).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  have h2 : X.trace.re = ∑ i, (X i i).re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [h1, h2, sq, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => minor X hX i j

theorem trace_sq_ge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef)
    (ht : M.trace = (n : ℂ)) : (n : ℝ) ≤ (M * M).trace.re := by
  have hherm := hM.isHermitian
  have hnn : ∀ i j, 0 ≤ (M i j * M j i).re := by
    intro i j
    rw [← hherm.apply j i, Complex.mul_re]
    have hr : (star (M i j)).re = (M i j).re := rfl
    have hi : (star (M i j)).im = -(M i j).im := rfl
    rw [hr, hi]
    nlinarith [sq_nonneg (M i j).re, sq_nonneg (M i j).im]
  have hS : (M * M).trace.re = ∑ i, ∑ j, (M i j * M j i).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  have hT : ∑ i, (M i i).re = (n : ℝ) := by
    have h := congrArg Complex.re ht
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.natCast_re] using h
  have hlow : ∑ i, (M i i).re ^ 2 ≤ (M * M).trace.re := by
    rw [hS]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : (M i i * M i i).re = (M i i).re ^ 2 := by
      rw [Complex.mul_re, diag_im M hM i]; ring
    rw [← e]
    exact Finset.single_le_sum (f := fun j => (M i j * M j i).re) (fun j _ => hnn i j)
      (Finset.mem_univ i)
  have hq : 0 ≤ ∑ i, ((M i i).re - 1) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ((M i i).re - 1) ^ 2
      = ∑ i, (M i i).re ^ 2 - 2 * ∑ i, (M i i).re + n := by
    have e : ∀ i : Fin n, ((M i i).re - 1) ^ 2 = (M i i).re ^ 2 - 2 * (M i i).re + 1 :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp
  linarith

theorem key_bound (w : World)
    (N : ∀ u v : Fin w.n → ℂ, star u ⬝ᵥ v = 0 →
      overlap (w.evap (pureState u)) (w.evap (pureState v)) ≤ 0)
    (u : Fin w.n → ℂ) :
    (star u ⬝ᵥ u).re ^ 2 * overlap (w.evap (pureState u)) (w.evap 1)
      ≤ (star u ⬝ᵥ u).re * overlap (w.evap (pureState u)) (w.evap (pureState u)) := by
  have hc : star u ⬝ᵥ u = (((star u ⬝ᵥ u).re : ℝ) : ℂ) := c_real u
  have h1 : w.evap ((star u ⬝ᵥ u) • pureState u + ∑ k, pureState (fvec u k))
      = w.evap (((star u ⬝ᵥ u) * (star u ⬝ᵥ u)) • (1 : Matrix (Fin w.n) (Fin w.n) ℂ)) := by
    rw [frame]
  rw [map_add, map_smul, map_sum, map_smul] at h1
  rw [hc] at h1
  have h2 := congrArg (fun X => (w.evap (pureState u) * X).trace) h1
  simp only [mul_add, mul_smul_comm, Finset.mul_sum, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul] at h2
  have h3 := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at h3
  have hneg : ∑ k, (w.evap (pureState u) * w.evap (pureState (fvec u k))).trace.re ≤ 0 :=
    Finset.sum_nonpos fun k _ => N u (fvec u k) (fvec_orth u k)
  unfold overlap
  rw [sq]
  linarith

theorem term_bound (w : World)
    (N : ∀ u v : Fin w.n → ℂ, star u ⬝ᵥ v = 0 →
      overlap (w.evap (pureState u)) (w.evap (pureState v)) ≤ 0)
    (u : Fin w.n → ℂ) :
    overlap (w.evap (pureState u)) (w.evap 1) ≤ (star u ⬝ᵥ u).re := by
  have kb := key_bound w N u
  have hpsd := w.pos_pres _ (pureState_psd u)
  have hp := purity_le _ hpsd
  have htr : (w.evap (pureState u)).trace.re = (star u ⬝ᵥ u).re := by
    rw [w.trace_pres, trace_pureState]
  rw [htr] at hp
  have hr0 := dot_re_nonneg u
  rcases hr0.lt_or_eq with hpos | hzero
  · have hY : overlap (w.evap (pureState u)) (w.evap (pureState u))
        ≤ (star u ⬝ᵥ u).re ^ 2 := hp
    have h3 : (star u ⬝ᵥ u).re ^ 2 * overlap (w.evap (pureState u)) (w.evap 1)
        ≤ (star u ⬝ᵥ u).re ^ 2 * (star u ⬝ᵥ u).re := by
      calc _ ≤ _ := kb
        _ ≤ (star u ⬝ᵥ u).re * (star u ⬝ᵥ u).re ^ 2 :=
          mul_le_mul_of_nonneg_left hY hpos.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (pow_pos hpos 2)
  · have hu : u = 0 := by
      funext i
      have hre : ∑ j, ((u j).re ^ 2 + (u j).im ^ 2) = 0 := by
        have e : (star u ⬝ᵥ u).re = ∑ j, ((u j).re ^ 2 + (u j).im ^ 2) := by
          unfold dotProduct
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hr : (star u j).re = (u j).re := rfl
          have hi : (star u j).im = -(u j).im := rfl
          rw [Complex.mul_re, hr, hi]
          ring
        rw [← e, ← hzero]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hre i
        (Finset.mem_univ i)
      have h1 : (u i).re ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (u i).im]) (sq_nonneg _)
      have h2 : (u i).im ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (u i).re]) (sq_nonneg _)
      apply Complex.ext
      · simpa using h1
      · simpa using h2
    subst hu
    have h0 : pureState (0 : Fin w.n → ℂ) = 0 := by
      ext i j
      simp [pureState, vecMulVec_apply, Matrix.zero_apply]
    rw [h0, map_zero]
    simp [overlap]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  unfold Result
  obtain ⟨ψ, hψ, hpur⟩ := hH
  by_contra hR
  have N : ∀ u v : Fin w.n → ℂ, star u ⬝ᵥ v = 0 →
      overlap (w.evap (pureState u)) (w.evap (pureState v)) ≤ 0 := by
    intro u v huv
    by_contra hlt
    exact hR ⟨u, v, huv, not_le.mp hlt⟩
  have hMpsd : (w.evap 1).PosSemidef := w.pos_pres 1 Matrix.PosSemidef.one
  have hMtr : (w.evap 1).trace = (w.n : ℂ) := by
    rw [w.trace_pres, Matrix.trace_one, Fintype.card_fin]
  have hlow : (w.n : ℝ) ≤ overlap (w.evap 1) (w.evap 1) := trace_sq_ge _ hMpsd hMtr
  have hfr := frame ψ
  simp only [hψ, one_smul, one_mul] at hfr
  have hdec : w.evap 1 = w.evap (pureState ψ) + ∑ k, w.evap (pureState (fvec ψ k)) := by
    rw [← hfr, map_add, map_sum]
  have e : w.evap 1 * w.evap 1
      = (w.evap (pureState ψ) + ∑ k, w.evap (pureState (fvec ψ k))) * w.evap 1 := by
    rw [← hdec]
  have hsplit : overlap (w.evap 1) (w.evap 1) = overlap (w.evap (pureState ψ)) (w.evap 1)
      + ∑ k, overlap (w.evap (pureState (fvec ψ k))) (w.evap 1) := by
    unfold overlap
    rw [e, add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum, Complex.add_re,
      Complex.re_sum]
  have kb := key_bound w N ψ
  simp only [hψ, Complex.one_re, one_pow, one_mul] at kb
  have hpe : overlap (w.evap (pureState ψ)) (w.evap (pureState ψ))
      = purity (w.evap (pureState ψ)) := rfl
  have hk : ∑ k, overlap (w.evap (pureState (fvec ψ k))) (w.evap 1)
      ≤ ∑ k, (star (fvec ψ k) ⬝ᵥ fvec ψ k).re :=
    Finset.sum_le_sum fun k _ => term_bound w N (fvec ψ k)
  have hsum : 1 + ∑ k, (star (fvec ψ k) ⬝ᵥ fvec ψ k).re = (w.n : ℝ) := by
    have h := congrArg (fun X => (Matrix.trace X).re) (frame ψ)
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, trace_pureState,
      Matrix.trace_one, Fintype.card_fin, hψ, smul_eq_mul, one_mul, mul_one, Complex.add_re,
      Complex.re_sum, Complex.one_re, Complex.natCast_re] at h
    linarith
  linarith

/-- Unitary (identity) evolution on a qubit. -/
def idWorld : World where
  n := 2
  evap := LinearMap.id
  trace_pres := fun _ => rfl
  pos_pres := fun _ h => h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨idWorld, ?_⟩
  unfold Result
  rintro ⟨u, v, huv, hpos⟩
  have h0 : overlap (idWorld.evap (pureState u)) (idWorld.evap (pureState v)) = 0 := by
    show ((pureState u * pureState v).trace).re = 0
    rw [pureState_mul_orth u v huv, Matrix.trace_zero, Complex.zero_re]
  linarith
