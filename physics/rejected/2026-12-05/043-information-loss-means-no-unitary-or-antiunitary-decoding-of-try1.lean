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

/-- No unitary or antiunitary (Wigner symmetry) decoding of the final radiation
returns every normalised pure infalling state. -/
def Result (w : World) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin w.n) ℂ, ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
    U * w.evap (pureState ψ) * star U ≠ pureState ψ ∧
    U * (w.evap (pureState ψ))ᵀ * star U ≠ pureState ψ

-- @@ Proof
open Matrix

theorem purity_pure {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    purity (pureState ψ) = 1 := by
  have key : (pureState ψ * pureState ψ).trace = (star ψ ⬝ᵥ ψ) * (star ψ ⬝ᵥ ψ) := by
    simp only [pureState, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold purity
  rw [key, h]
  simp

theorem purity_conj {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (σ : Matrix (Fin n) (Fin n) ℂ) :
    purity (U * σ * star U) = purity σ := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  unfold purity
  have hm : U * σ * star U * (U * σ * star U) = U * (σ * σ) * star U := by
    calc U * σ * star U * (U * σ * star U)
        = U * σ * (star U * U) * σ * star U := by simp only [Matrix.mul_assoc]
      _ = U * (σ * σ) * star U := by
        rw [h1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [hm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem purity_transpose {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) :
    purity σᵀ = purity σ := by
  unfold purity
  rw [← Matrix.transpose_mul, Matrix.trace_transpose]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw U hU
  obtain ⟨ψ, hψ, hlt⟩ := hw
  refine ⟨ψ, hψ, ?_, ?_⟩
  · intro h
    have e := congrArg purity h
    rw [purity_conj U hU, purity_pure ψ hψ] at e
    linarith
  · intro h
    have e := congrArg purity h
    rw [purity_conj U hU, purity_transpose, purity_pure ψ hψ] at e
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  obtain ⟨ψ, _, h1, _⟩ := h 1 (one_mem _)
  apply h1
  rw [Matrix.one_mul, star_one, Matrix.mul_one]
  rfl
