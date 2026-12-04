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

/-- Evaporation is implemented by a single operator `A` (unitary or not). -/
def conjLaw (w : World) (A : Matrix (Fin w.n) (Fin w.n) ℂ) : Prop :=
  ∀ ρ, w.evap ρ = A * ρ * Aᴴ

/-- Evaporation is implemented by a single operator after transposition
(the action of an antiunitary symmetry when `A` is unitary). -/
def antiLaw (w : World) (A : Matrix (Fin w.n) (Fin w.n) ℂ) : Prop :=
  ∀ ρ, w.evap ρ = A * ρᵀ * Aᴴ

/-- Evaporation completely erases the input and emits a fixed pure state `φ`. -/
def resetLaw (w : World) (φ : Fin w.n → ℂ) : Prop :=
  ∀ ρ, w.evap ρ = ρ.trace • pureState φ

/-- No single-operator law, no transposed single-operator law, and no
total erasure to a fixed pure state describes the evaporation. -/
def Result (w : World) : Prop :=
  ∀ (A : Matrix (Fin w.n) (Fin w.n) ℂ) (φ : Fin w.n → ℂ),
    ¬ conjLaw w A ∧ ¬ antiLaw w A ∧ ¬ resetLaw w φ

-- @@ Proof
open Matrix

lemma trace_pureState {n : ℕ} (ψ : Fin n → ℂ) :
    (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
  simp only [pureState, Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma trace_pureState_mul {n : ℕ} (φ : Fin n → ℂ) :
    (pureState φ * pureState φ).trace = (pureState φ).trace ^ 2 := by
  unfold pureState
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

lemma purity_of_trace_one {n : ℕ} (φ : Fin n → ℂ) (h : (pureState φ).trace = 1) :
    purity (pureState φ) = 1 := by
  unfold purity
  rw [trace_pureState_mul, h]
  simp

lemma mul_vecMulVec' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    A * vecMulVec u v = vecMulVec (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma vecMulVec_mul' {n : ℕ} (u v : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    vecMulVec u v * B = vecMulVec u (v ᵥ* B) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma star_mulVec' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    star u ᵥ* Aᴴ = star (A *ᵥ u) :=
  (Matrix.star_mulVec A u).symm

lemma conj_pureState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    A * pureState ψ * Aᴴ = pureState (A *ᵥ ψ) := by
  unfold pureState
  rw [mul_vecMulVec', vecMulVec_mul', star_mulVec']

lemma transpose_pureState {n : ℕ} (ψ : Fin n → ℂ) :
    (pureState ψ)ᵀ = pureState (star ψ) := by
  ext i j
  simp [pureState, vecMulVec_apply, mul_comm]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw A φ
  obtain ⟨ψ, hψ, hlt⟩ := hw
  have htr : (pureState ψ).trace = 1 := by
    rw [trace_pureState]
    exact hψ
  refine ⟨?_, ?_, ?_⟩
  · intro hA
    have hA' : ∀ ρ, w.evap ρ = A * ρ * Aᴴ := hA
    have e : w.evap (pureState ψ) = pureState (A *ᵥ ψ) := by
      rw [hA' (pureState ψ), conj_pureState]
    have t := w.trace_pres (pureState ψ)
    rw [e, htr] at t
    have p := purity_of_trace_one _ t
    rw [e] at hlt
    linarith
  · intro hA
    have hA' : ∀ ρ, w.evap ρ = A * ρᵀ * Aᴴ := hA
    have e : w.evap (pureState ψ) = pureState (A *ᵥ star ψ) := by
      rw [hA' (pureState ψ), transpose_pureState, conj_pureState]
    have t := w.trace_pres (pureState ψ)
    rw [e, htr] at t
    have p := purity_of_trace_one _ t
    rw [e] at hlt
    linarith
  · intro hφ
    have hφ' : ∀ ρ, w.evap ρ = ρ.trace • pureState φ := hφ
    have e : w.evap (pureState ψ) = pureState φ := by
      rw [hφ' (pureState ψ), htr, one_smul]
    have t := w.trace_pres (pureState ψ)
    rw [e, htr] at t
    have p := purity_of_trace_one _ t
    rw [e] at hlt
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, fun h => (h 1 0).1 ?_⟩
  intro ρ
  have h1 : (1 : Matrix (Fin unitaryWorld.n) (Fin unitaryWorld.n) ℂ) * ρ * 1ᴴ = ρ := by
    simp
  rw [h1]
  rfl
