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

/-- Information loss forces a nontrivial state space, and some sharp
rank-one projector of the infalling matter is mapped to a non-projector. -/
def Result (w : World) : Prop :=
  2 ≤ w.n ∧
  ∃ P : Matrix (Fin w.n) (Fin w.n) ℂ,
    P * P = P ∧ Matrix.conjTranspose P = P ∧ P.trace = 1 ∧
      w.evap P * w.evap P ≠ w.evap P

-- @@ Proof
open Matrix

theorem pure_idem {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  have h' : ∑ k, star (ψ k) * ψ k = 1 := by
    simpa only [dotProduct, Pi.star_apply] using h
  ext i j
  simp only [pureState, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_congr rfl
      (g := fun k => ψ i * star (ψ j) * (star (ψ k) * ψ k)) (fun k _ => by ring),
    ← Finset.mul_sum, h', mul_one]

theorem pure_herm {n : ℕ} (ψ : Fin n → ℂ) :
    Matrix.conjTranspose (pureState ψ) = pureState ψ := by
  ext i j
  simp only [pureState, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, star_mul', star_star]
  ring

theorem pure_trace {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    (pureState ψ).trace = 1 := by
  have h' : ∑ k, star (ψ k) * ψ k = 1 := by
    simpa only [dotProduct, Pi.star_apply] using h
  rw [← h']
  simp only [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply,
    Pi.star_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem trace_sq_sub {ι : Type*} [Fintype ι] [Subsingleton ι] (M : Matrix ι ι ℂ) :
    (M * M).trace = M.trace * M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [Subsingleton.elim k i]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨ψ, hψ, hlt⟩ := h
  have htr : (w.evap (pureState ψ)).trace = 1 := by
    rw [w.trace_pres, pure_trace ψ hψ]
  refine ⟨?_, pureState ψ, pure_idem ψ hψ, pure_herm ψ, pure_trace ψ hψ, ?_⟩
  · by_contra hn
    push_neg at hn
    haveI : Subsingleton (Fin w.n) :=
      ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    have hp : purity (w.evap (pureState ψ)) = 1 := by
      unfold purity
      rw [trace_sq_sub, htr]
      simp
    linarith
  · intro heq
    have hp : purity (w.evap (pureState ψ)) = 1 := by
      unfold purity
      rw [heq, htr]
      simp
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, fun h => ?_⟩
  have h1 : unitaryWorld.n = 1 := rfl
  have h2 := h.1
  omega
