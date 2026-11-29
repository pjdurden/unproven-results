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
/-- Information loss forces at least two asymptotic states, and the
superscattering map fails to respect operator products. -/
def Result (w : World) : Prop :=
  2 ≤ w.n ∧ ∃ A B : Matrix (Fin w.n) (Fin w.n) ℂ, w.evap (A * B) ≠ w.evap A * w.evap B

-- @@ Proof
open Matrix

lemma trace_pureState {n : ℕ} (ψ : Fin n → ℂ) : (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
  unfold Matrix.trace dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_apply, pureState, vecMulVec_apply, Pi.star_apply]
  exact mul_comm _ _

lemma pureState_mul_self {n : ℕ} (ψ : Fin n → ℂ) :
    pureState ψ * pureState ψ = (star ψ ⬝ᵥ ψ) • pureState ψ := by
  ext i j
  refine (Matrix.mul_apply).trans ?_
  rw [show ((star ψ ⬝ᵥ ψ) • pureState ψ) i j = (star ψ ⬝ᵥ ψ) * pureState ψ i j from rfl]
  unfold dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pureState, vecMulVec_apply, Pi.star_apply]
  ring

lemma pureState_idem {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  rw [pureState_mul_self, h, one_smul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨ψ, hψ, hlt⟩ := h
  have ht : (w.evap (pureState ψ)).trace = 1 := by
    rw [w.trace_pres, trace_pureState, hψ]
  refine ⟨?_, pureState ψ, pureState ψ, ?_⟩
  · by_contra hn
    have hle : w.n ≤ 1 := by omega
    have : Subsingleton (Fin w.n) :=
      ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    have hne : Nonempty (Fin w.n) := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      haveI := hE
      have h0 : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct, Finset.univ_eq_empty]
      rw [h0] at hψ
      exact zero_ne_one hψ
    obtain ⟨i0⟩ := hne
    set σ := w.evap (pureState ψ) with hσ
    have h1 : σ.trace = σ i0 i0 := by
      unfold Matrix.trace
      rw [Fintype.sum_subsingleton _ i0, diag_apply]
    have h2 : (σ * σ).trace = σ i0 i0 * σ i0 i0 := by
      unfold Matrix.trace
      rw [Fintype.sum_subsingleton _ i0, diag_apply]
      exact (Matrix.mul_apply).trans (Fintype.sum_subsingleton _ i0)
    have h1' : σ i0 i0 = 1 := by rw [← h1, ht]
    have hp : purity σ = 1 := by
      unfold purity
      simp [h2, h1']
    linarith
  · intro hmul
    rw [pureState_idem ψ hψ] at hmul
    have hp : purity (w.evap (pureState ψ)) = 1 := by
      unfold purity
      rw [← hmul]
      simp [ht]
    linarith

/-- The identity map on qubit density matrices: a valid world that is multiplicative. -/
def idQubitWorld : World where
  n := 2
  evap := LinearMap.id
  trace_pres := fun _ => rfl
  pos_pres := fun _ h => h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨idQubitWorld, ?_⟩
  intro h
  obtain ⟨_, A, B, hAB⟩ := h
  exact hAB rfl
