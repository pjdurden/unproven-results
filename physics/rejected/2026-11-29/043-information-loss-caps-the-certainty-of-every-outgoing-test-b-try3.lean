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

/-- Probability (real part of the expectation) that a state `σ` passes the
yes/no test "is the system in the pure state `φ`?". -/
def fidelityWith {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℝ :=
  (star φ ⬝ᵥ (σ *ᵥ φ)).re

/-- Some normalised pure infalling state yields radiation that no outgoing pure-state
test can confirm with certainty: all test probabilities are bounded by one `c < 1`. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∃ c : ℝ, c < 1 ∧
    ∀ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 → fidelityWith (w.evap (pureState ψ)) φ ≤ c

-- @@ Proof
open Matrix
open scoped ComplexOrder

lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma cs {n : ℕ} (a v : Fin n → ℂ) (hv : ∑ j, ‖v j‖ ^ 2 = 1) :
    ‖∑ j, a j * v j‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2 := by
  have h1 : ‖∑ j, a j * v j‖ ≤ ∑ j, ‖a j‖ * ‖v j‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => a j * v j)
  have h2 : (∑ j, ‖a j‖ * ‖v j‖) ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hv, mul_one] at h2
  calc ‖∑ j, a j * v j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖v j‖) ^ 2 := by gcongr
    _ ≤ _ := h2

lemma purity_eq {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σ.IsHermitian) :
    purity σ = ∑ i, ∑ j, ‖σ i j‖ ^ 2 := by
  unfold purity
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hσ.apply j i, mul_comm]
  exact re_star_mul_self _

lemma fid_sq_le {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σ.IsHermitian)
    (φ : Fin n → ℂ) (hφ : star φ ⬝ᵥ φ = 1) :
    fidelityWith σ φ ^ 2 ≤ purity σ := by
  have hn : ∑ j, ‖φ j‖ ^ 2 = 1 := by
    have := congrArg Complex.re hφ
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => (re_star_mul_self (φ j)).symm
  have hn' : ∑ j, ‖star (φ j)‖ ^ 2 = 1 := by simpa only [norm_star] using hn
  have hx : ∀ i, ‖(σ *ᵥ φ) i‖ ^ 2 ≤ ∑ j, ‖σ i j‖ ^ 2 := fun i => by
    have e : (σ *ᵥ φ) i = ∑ j, σ i j * φ j := rfl
    rw [e]
    exact cs (fun j => σ i j) φ hn
  have ht : ‖star φ ⬝ᵥ (σ *ᵥ φ)‖ ^ 2 ≤ ∑ i, ‖(σ *ᵥ φ) i‖ ^ 2 := by
    have e : star φ ⬝ᵥ (σ *ᵥ φ) = ∑ i, (σ *ᵥ φ) i * star (φ i) := by
      unfold dotProduct
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact cs (σ *ᵥ φ) (fun i => star (φ i)) hn'
  have hre : fidelityWith σ φ ^ 2 ≤ ‖star φ ⬝ᵥ (σ *ᵥ φ)‖ ^ 2 := by
    unfold fidelityWith
    have := mul_self_nonneg (star φ ⬝ᵥ (σ *ᵥ φ)).im
    rw [Complex.sq_norm, Complex.normSq_apply, sq]
    linarith
  rw [purity_eq σ hσ]
  calc fidelityWith σ φ ^ 2 ≤ ‖star φ ⬝ᵥ (σ *ᵥ φ)‖ ^ 2 := hre
    _ ≤ ∑ i, ‖(σ *ᵥ φ) i‖ ^ 2 := ht
    _ ≤ ∑ i, ∑ j, ‖σ i j‖ ^ 2 := Finset.sum_le_sum fun i _ => hx i

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨ψ, hψ, hp⟩ := h
  have hσ : (w.evap (pureState ψ)).IsHermitian :=
    (w.pos_pres (pureState ψ) (Matrix.posSemidef_vecMulVec_self_star ψ)).isHermitian
  refine ⟨ψ, hψ, Real.sqrt (purity (w.evap (pureState ψ))), ?_, ?_⟩
  · exact (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hp)
  · intro φ hφ
    exact (le_abs_self _).trans (Real.abs_le_sqrt (fid_sq_le _ hσ φ hφ))

lemma fid_one (ψ : Fin 1 → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    fidelityWith (pureState ψ) ψ = 1 := by
  have h1 : star (ψ 0) * ψ 0 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_one, Pi.star_apply] using h
  have hP : pureState ψ = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.one_apply_eq]
    show ψ 0 * star (ψ 0) = 1
    rw [mul_comm]
    exact h1
  unfold fidelityWith
  rw [hP, Matrix.one_mulVec, h]
  exact Complex.one_re

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  obtain ⟨ψ, hψ, c, hc, hall⟩ := h
  have h1 : fidelityWith (pureState (ψ : Fin 1 → ℂ)) ψ = 1 := fid_one ψ hψ
  have h2 : fidelityWith (unitaryWorld.evap (pureState ψ)) ψ = 1 := h1
  have h3 := hall ψ hψ
  linarith
