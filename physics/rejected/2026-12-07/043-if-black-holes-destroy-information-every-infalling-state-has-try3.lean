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

/-- Near every infalling state `φ` (within any `ε`, in squared norm) there is an
infalling state `χ` whose final radiation `ρ = evap |χ⟩⟨χ|` is not pure:
`Tr(ρ²) ≠ (Tr ρ)²`, using `Tr ρ = ⟨χ|χ⟩`. -/
def Result (w : World) : Prop :=
  ∀ φ : Fin w.n → ℂ, ∀ ε : ℝ, 0 < ε → ∃ χ : Fin w.n → ℂ,
    (star (χ - φ) ⬝ᵥ (χ - φ)).re < ε ∧
    purity (w.evap (pureState χ)) ≠ (star χ ⬝ᵥ χ).re ^ 2

-- @@ Proof
open Matrix
open scoped ComplexOrder

lemma pure_line {n : ℕ} (φ ψ : Fin n → ℂ) (t : ℝ) :
    pureState (φ + (t:ℂ) • ψ) = pureState φ
      + (t:ℂ) • (vecMulVec φ (star ψ) + vecMulVec ψ (star φ))
      + ((t^2:ℝ):ℂ) • pureState ψ := by
  ext i j
  simp only [pureState, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

lemma dot_smul_self {n : ℕ} (ψ : Fin n → ℂ) (t : ℝ) :
    star ((t:ℂ) • ψ) ⬝ᵥ ((t:ℂ) • ψ) = ((t^2:ℝ):ℂ) * (star ψ ⬝ᵥ ψ) := by
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

lemma dot_line {n : ℕ} (φ ψ : Fin n → ℂ) (t : ℝ) :
    (star (φ + (t:ℂ) • ψ) ⬝ᵥ (φ + (t:ℂ) • ψ)).re =
      (star φ ⬝ᵥ φ).re + t * (star φ ⬝ᵥ ψ + star ψ ⬝ᵥ φ).re + t^2 * (star ψ ⬝ᵥ ψ).re := by
  have h : star (φ + (t:ℂ) • ψ) ⬝ᵥ (φ + (t:ℂ) • ψ) =
      star φ ⬝ᵥ φ + (t:ℂ) * (star φ ⬝ᵥ ψ + star ψ ⬝ᵥ φ) + ((t^2:ℝ):ℂ) * (star ψ ⬝ᵥ ψ) := by
    simp only [dotProduct, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [h]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma trace_sq_expand {n : ℕ} (a b c : Matrix (Fin n) (Fin n) ℂ) (x y : ℂ) :
    ((a + x • b + y • c) * (a + x • b + y • c)).trace =
      (a*a).trace + x * ((a*b).trace + (b*a).trace) + x*x*(b*b).trace
      + y*((a*c).trace + (c*a).trace) + x*y*((b*c).trace + (c*b).trace)
      + y*y*(c*c).trace := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, trace_add,
    trace_smul, smul_eq_mul]
  ring

lemma purity_expand {n : ℕ} (a b c : Matrix (Fin n) (Fin n) ℂ) (x y : ℝ) :
    purity (a + (x:ℂ) • b + (y:ℂ) • c) =
      (a*a).trace.re + x * ((a*b).trace + (b*a).trace).re + x*x*(b*b).trace.re
      + y*((a*c).trace + (c*a).trace).re + x*y*((b*c).trace + (c*b).trace).re
      + y*y*(c*c).trace.re := by
  unfold purity
  rw [trace_sq_expand]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma exists_poly (P0 Q1 Q2 Q3 Q4 P4 n0 n1 : ℝ) :
    ∃ p : Polynomial ℝ, p.coeff 4 = P4 - 1 ∧ ∀ t : ℝ,
      (P0 + t*Q1 + t*t*Q2 + t^2*Q3 + t*t^2*Q4 + t^2*t^2*P4) - (n0 + t*n1 + t^2*1)^2
        = p.eval t := by
  refine ⟨Polynomial.C (P0 - n0^2) + Polynomial.C (Q1 - 2*n0*n1) * Polynomial.X
    + Polynomial.C (Q2 + Q3 - n1^2 - 2*n0) * Polynomial.X^2
    + Polynomial.C (Q4 - 2*n1) * Polynomial.X^3
    + Polynomial.C (P4 - 1) * Polynomial.X^4, ?_, ?_⟩
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_X] <;> norm_num
  · intro t
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring

lemma diff_poly' {n : ℕ} (a b c : Matrix (Fin n) (Fin n) ℂ) (n0 n1 : ℝ) :
    ∃ p : Polynomial ℝ, p.coeff 4 = purity c - 1 ∧ ∀ t : ℝ,
      purity (a + (t:ℂ) • b + ((t^2:ℝ):ℂ) • c) - (n0 + t*n1 + t^2*1)^2 = p.eval t := by
  obtain ⟨p, hp4, hpe⟩ := exists_poly (a*a).trace.re ((a*b).trace + (b*a).trace).re
    (b*b).trace.re ((a*c).trace + (c*a).trace).re ((b*c).trace + (c*b).trace).re
    (c*c).trace.re n0 n1
  refine ⟨p, hp4, fun t => ?_⟩
  rw [← hpe t, purity_expand] <;> ring

lemma fin1_pure (χ : Fin 1 → ℂ) : purity (pureState χ) = (star χ ⬝ᵥ χ).re ^ 2 := by
  unfold purity pureState
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
    Fin.sum_univ_one, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h φ ε hε
  obtain ⟨ψ, hψ, hlt⟩ := h
  obtain ⟨p, hp4, hpe⟩ := diff_poly' (w.evap (pureState φ))
    (w.evap (vecMulVec φ (star ψ) + vecMulVec ψ (star φ))) (w.evap (pureState ψ))
    (star φ ⬝ᵥ φ).re (star φ ⬝ᵥ ψ + star ψ ⬝ᵥ φ).re
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hp4
    linarith
  have hδ : (0:ℝ) < min 1 ε := lt_min one_pos hε
  obtain ⟨t, ht, hnot⟩ :=
    ((Set.Ioo_infinite hδ).diff (Polynomial.finite_setOf_isRoot hp0)).nonempty
  refine ⟨φ + (t:ℂ) • ψ, ?_, ?_⟩
  · have e1 : φ + (t:ℂ) • ψ - φ = (t:ℂ) • ψ := by abel
    rw [e1, dot_smul_self, hψ, mul_one, Complex.ofReal_re]
    have h1 : 0 < t := ht.1
    have h2 := lt_min_iff.mp ht.2
    nlinarith [h2.1, h2.2]
  · intro heq
    apply hnot
    show Polynomial.eval t p = 0
    rw [← hpe t]
    rw [pure_line, map_add, map_add, map_smul, map_smul, dot_line, hψ, Complex.one_re] at heq
    rw [heq, sub_self]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, fun h => ?_⟩
  obtain ⟨χ, -, hne⟩ := h 0 1 one_pos
  exact hne (fin1_pure χ)
