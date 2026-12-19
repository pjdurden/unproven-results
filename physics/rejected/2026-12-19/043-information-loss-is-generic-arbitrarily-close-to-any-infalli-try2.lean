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

/-- Information loss is generic: given any infalling state vector `φ` and any
tolerance `ε > 0`, some state vector `φ'` with every component within `ε` of `φ`
evaporates into a mixed state, `Tr(ρ²) ≠ (Tr ρ)²`. -/
def Result (w : World) : Prop :=
  ∀ φ : Fin w.n → ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ φ' : Fin w.n → ℂ, (∀ i, ‖φ' i - φ i‖ < ε) ∧
      purity (w.evap (pureState φ')) ≠ ((w.evap (pureState φ')).trace.re) ^ 2

-- @@ Proof
open Matrix

lemma pureState_line {n : ℕ} (φ ψ : Fin n → ℂ) (t : ℝ) :
    pureState (φ + (t:ℂ) • ψ) = pureState φ + (t:ℂ) • (vecMulVec φ (star ψ) + vecMulVec ψ (star φ))
      + ((t ^ 2 : ℝ) : ℂ) • pureState ψ := by
  have hs : star (t:ℂ) = (t:ℂ) := by
    first
    | exact Complex.conj_ofReal t
    | (rw [Complex.star_def]; exact Complex.conj_ofReal t)
  ext i j
  simp only [pureState, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, Pi.star_apply, star_add, star_mul', hs, smul_eq_mul, Complex.ofReal_pow]
  ring

lemma trace_pureState {n : ℕ} (ψ : Fin n → ℂ) : (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
  first
  | (simp only [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, dotProduct,
      Pi.star_apply]
     exact Finset.sum_congr rfl (fun i _ => mul_comm _ _))
  | (simp [Matrix.trace, pureState, Matrix.vecMulVec_apply, dotProduct, mul_comm])
  | (unfold Matrix.trace pureState dotProduct
     exact Finset.sum_congr rfl (fun i _ => mul_comm _ _))

lemma trace_re_quad {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (A + (t:ℂ) • B + ((t ^ 2 : ℝ) : ℂ) • C).trace.re
      = A.trace.re + t * B.trace.re + t ^ 2 * C.trace.re := by
  first
  | (simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]; done)
  | (simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; done)
  | (simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring)

lemma purity_quad {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    purity (A + (t:ℂ) • B + ((t ^ 2 : ℝ) : ℂ) • C) =
      (A * A).trace.re + t * ((A * B).trace.re + (B * A).trace.re)
      + t ^ 2 * ((A * C).trace.re + (B * B).trace.re + (C * A).trace.re)
      + t ^ 3 * ((B * C).trace.re + (C * B).trace.re) + t ^ 4 * (C * C).trace.re := by
  unfold purity
  first
  | (simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
     ring)
  | (simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
     ring)

lemma quad_expand' {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) :
    ∃ q0 q1 q2 q3 : ℝ, ∀ t : ℝ,
      purity (A + (t:ℂ) • B + ((t ^ 2 : ℝ) : ℂ) • C)
        - ((A + (t:ℂ) • B + ((t ^ 2 : ℝ) : ℂ) • C).trace.re) ^ 2
        = q0 + q1 * t + q2 * t ^ 2 + q3 * t ^ 3
          + ((C * C).trace.re - C.trace.re ^ 2) * t ^ 4 := by
  refine ⟨(A * A).trace.re - A.trace.re ^ 2,
    (A * B).trace.re + (B * A).trace.re - 2 * A.trace.re * B.trace.re,
    (A * C).trace.re + (B * B).trace.re + (C * A).trace.re
      - (B.trace.re ^ 2 + 2 * A.trace.re * C.trace.re),
    (B * C).trace.re + (C * B).trace.re - 2 * B.trace.re * C.trace.re, fun t => ?_⟩
  rw [purity_quad, trace_re_quad]
  ring

lemma exists_small_nonroot (q0 q1 q2 q3 q4 δ : ℝ) (h4 : q4 ≠ 0) (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo (0:ℝ) δ, q0 + q1 * t + q2 * t ^ 2 + q3 * t ^ 3 + q4 * t ^ 4 ≠ 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, p = Polynomial.C q0 + Polynomial.C q1 * Polynomial.X
      + Polynomial.C q2 * Polynomial.X ^ 2 + Polynomial.C q3 * Polynomial.X ^ 3
      + Polynomial.C q4 * Polynomial.X ^ 4 := ⟨_, rfl⟩
  have hev : ∀ t : ℝ, p.eval t = q0 + q1 * t + q2 * t ^ 2 + q3 * t ^ 3 + q4 * t ^ 4 := by
    intro t
    rw [hp]
    first
    | (simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]; done)
    | (simp; ring)
  have hc : p.coeff 4 = q4 := by
    rw [hp]
    first
    | simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    | (simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]; norm_num)
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hc
    exact h4 hc.symm
  by_contra hcon
  push_neg at hcon
  apply hp0
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hsub : Set.Ioo (0:ℝ) δ ⊆ {x | p.IsRoot x} := by
    intro x hx
    have h1 := hcon x hx
    rw [← hev x] at h1
    first
    | exact h1
    | exact Polynomial.IsRoot.def.mpr h1
  first
  | exact Set.Infinite.mono hsub (Set.Ioo_infinite hδ)
  | exact Set.Infinite.mono hsub (Set.Ioo.infinite hδ)

lemma pure_one (φ : Fin 1 → ℂ) :
    purity (pureState φ) = ((pureState φ).trace.re) ^ 2 := by
  unfold purity
  rw [Matrix.trace_fin_one, Matrix.trace_fin_one]
  have hm : (pureState φ * pureState φ) 0 0 = pureState φ 0 0 * pureState φ 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one]
  rw [hm]
  have him : (pureState φ 0 0).im = 0 := by
    show (φ 0 * star (φ 0)).im = 0
    rw [Complex.mul_im]
    first
    | (show (φ 0).re * ((starRingEnd ℂ) (φ 0)).im + (φ 0).im * ((starRingEnd ℂ) (φ 0)).re = 0
       rw [Complex.conj_im, Complex.conj_re]
       ring)
    | (simp; ring)
    | simp
  rw [Complex.mul_re, him]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨ψ, hψ, hlt⟩ := h
  unfold Result
  intro φ ε hε
  have hX : ∀ t : ℝ, w.evap (pureState (φ + (t:ℂ) • ψ)) = w.evap (pureState φ)
      + (t:ℂ) • w.evap (vecMulVec φ (star ψ) + vecMulVec ψ (star φ))
      + ((t ^ 2 : ℝ) : ℂ) • w.evap (pureState ψ) := by
    intro t
    rw [pureState_line]
    simp only [map_add, map_smul]
  obtain ⟨q0, q1, q2, q3, hq⟩ := quad_expand' (w.evap (pureState φ))
    (w.evap (vecMulVec φ (star ψ) + vecMulVec ψ (star φ))) (w.evap (pureState ψ))
  have hC : (w.evap (pureState ψ)).trace.re = 1 := by
    rw [w.trace_pres, trace_pureState, hψ, Complex.one_re]
  have h4 : ((w.evap (pureState ψ) * w.evap (pureState ψ)).trace.re
      - (w.evap (pureState ψ)).trace.re ^ 2) ≠ 0 := by
    rw [hC, one_pow]
    unfold purity at hlt
    intro h0
    linarith
  have hpos : (0:ℝ) < ‖ψ‖ + 1 := by positivity
  have hδ : 0 < ε / (‖ψ‖ + 1) := div_pos hε hpos
  obtain ⟨t, ht, hne⟩ := exists_small_nonroot q0 q1 q2 q3 _ _ h4 hδ
  refine ⟨φ + (t:ℂ) • ψ, ?_, ?_⟩
  · intro i
    have ht1 : 0 < t := ht.1
    have hdiff : (φ + (t:ℂ) • ψ) i - φ i = (t:ℂ) * ψ i := by simp
    have hti : ‖(t:ℂ)‖ = t := by
      first
      | (rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht1])
      | (rw [Complex.norm_of_nonneg ht1.le])
      | simp [abs_of_pos ht1]
    rw [hdiff, norm_mul, hti]
    have h2 : ‖ψ i‖ ≤ ‖ψ‖ := norm_le_pi_norm ψ i
    have h3 : ε / (‖ψ‖ + 1) * (‖ψ‖ + 1) = ε := by
      first
      | exact div_mul_cancel₀ ε hpos.ne'
      | exact div_mul_cancel₀ hpos.ne' ε
      | field_simp
    have h5 : t * (‖ψ‖ + 1) < ε / (‖ψ‖ + 1) * (‖ψ‖ + 1) := mul_lt_mul_of_pos_right ht.2 hpos
    rw [h3] at h5
    have h6 : t * ‖ψ i‖ ≤ t * ‖ψ‖ := mul_le_mul_of_nonneg_left h2 ht1.le
    have h7 : t * (‖ψ‖ + 1) = t * ‖ψ‖ + t := by ring
    linarith
  · rw [hX t]
    intro heq
    apply hne
    rw [← hq t, heq, sub_self]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨φ', -, hne⟩ := h 0 1 one_pos
  apply hne
  exact pure_one φ'
