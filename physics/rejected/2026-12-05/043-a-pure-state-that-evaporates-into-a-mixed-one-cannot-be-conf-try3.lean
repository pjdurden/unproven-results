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

/-- Probability `Re ⟨φ|ρ|φ⟩` that the state `ρ` passes the sharp test "is the system in `φ`?". -/
def testProb {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℝ :=
  (star φ ⬝ᵥ (ρ *ᵥ φ)).re

/-- Some infalling pure state yields radiation that no rank-one test confirms
with probability above a fixed `δ < 1`. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∃ δ : ℝ, δ < 1 ∧
    ∀ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 → testProb (w.evap (pureState ψ)) φ ≤ δ

-- @@ Proof
open Matrix
open scoped ComplexOrder

lemma trace_pureState_mul {n : ℕ} (φ : Fin n → ℂ) (σ : Matrix (Fin n) (Fin n) ℂ) :
    (pureState φ * σ).trace = star φ ⬝ᵥ (σ *ᵥ φ) := by
  first
  | (simp only [pureState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum];
     rw [Finset.sum_comm];
     exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)
  | (simp only [pureState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec,
      Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum];
     rw [Finset.sum_comm];
     exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)

lemma pureState_mulVec_dot {n : ℕ} (φ : Fin n → ℂ) (h : star φ ⬝ᵥ φ = 1) :
    star φ ⬝ᵥ (pureState φ *ᵥ φ) = 1 := by
  have e : star φ ⬝ᵥ (pureState φ *ᵥ φ) = (star φ ⬝ᵥ φ) * (star φ ⬝ᵥ φ) := by
    first
    | (simp only [pureState, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul];
       exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)
    | (simp only [pureState, dotProduct, Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul];
       exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)
  rw [e, h, one_mul]

lemma trace_pure_sq {n : ℕ} (φ : Fin n → ℂ) (h : star φ ⬝ᵥ φ = 1) :
    (pureState φ * pureState φ).trace = 1 := by
  rw [trace_pureState_mul, pureState_mulVec_dot φ h]

lemma pureState_herm {n : ℕ} (φ : Fin n → ℂ) : (pureState φ)ᴴ = pureState φ := by
  ext i j
  first
  | (simp only [pureState, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul', star_star]; ring)
  | (simp only [pureState, Matrix.conjTranspose_apply, Matrix.vecMulVec, Matrix.of_apply,
      Pi.star_apply, star_mul', star_star]; ring)
  | (simp [pureState, Matrix.vecMulVec_apply, mul_comm])

lemma pureState_eq {n : ℕ} (ψ : Fin n → ℂ) :
    pureState ψ = (Matrix.of fun (_ : Fin 1) j => star (ψ j))ᴴ *
      Matrix.of fun (_ : Fin 1) j => star (ψ j) := by
  ext i j
  first
  | (simp [pureState, Matrix.mul_apply, Matrix.vecMulVec_apply]; done)
  | (simp [pureState, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring)
  | (simp [pureState, Matrix.mul_apply, Matrix.vecMulVec]; done)
  | (simp [pureState, Matrix.mul_apply, Matrix.vecMulVec]; ring)

lemma pureState_psd {n : ℕ} (ψ : Fin n → ℂ) : (pureState ψ).PosSemidef := by
  rw [pureState_eq]
  exact posSemidef_conjTranspose_mul_self _

lemma trace_re_nonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (Xᴴ * X).trace.re := by
  first
  | (simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum];
     refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_;
     rw [Complex.mul_re];
     have hr : (star (X j i)).re = (X j i).re := by
       first | rfl | exact Complex.conj_re _ | simp [Complex.star_def];
     have hi : (star (X j i)).im = -(X j i).im := by
       first | rfl | exact Complex.conj_im _ | simp [Complex.star_def];
     rw [hr, hi];
     nlinarith [mul_self_nonneg (X j i).re, mul_self_nonneg (X j i).im])
  | (have h := (posSemidef_conjTranspose_mul_self X).trace_nonneg;
     exact (Complex.le_def.mp h).1)

/-- Purity bounds every sharp-test probability: `2 p - 1 ≤ Tr σ²`. -/
lemma key_ineq {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σᴴ = σ)
    (φ : Fin n → ℂ) (hφ : star φ ⬝ᵥ φ = 1) :
    2 * testProb σ φ - 1 ≤ purity σ := by
  have hnn : 0 ≤ ((σ - pureState φ)ᴴ * (σ - pureState φ)).trace.re :=
    trace_re_nonneg _
  rw [conjTranspose_sub, hσ, pureState_herm φ] at hnn
  have hexp : ((σ - pureState φ) * (σ - pureState φ)).trace =
      (σ * σ).trace - (pureState φ * σ).trace - (pureState φ * σ).trace
        + (pureState φ * pureState φ).trace := by
    simp only [sub_mul, mul_sub, trace_sub]
    rw [trace_mul_comm σ (pureState φ)]
    ring
  rw [hexp, trace_pureState_mul φ σ, trace_pure_sq φ hφ] at hnn
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at hnn
  unfold purity testProb
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨ψ, hψ, hlt⟩ := hw
  unfold Result
  refine ⟨ψ, hψ, (1 + purity (w.evap (pureState ψ))) / 2, by linarith, ?_⟩
  intro φ hφ
  have hpsd := w.pos_pres _ (pureState_psd ψ)
  have hh : (w.evap (pureState ψ))ᴴ = w.evap (pureState ψ) := by
    first | exact hpsd.1 | exact hpsd.isHermitian
  have := key_ineq _ hh φ hφ
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨ψ, hψ, δ, hδ, hall⟩ := h
  have h1 := hall ψ hψ
  have e : testProb (unitaryWorld.evap (pureState ψ)) ψ = 1 := by
    show (star ψ ⬝ᵥ (pureState ψ *ᵥ ψ)).re = 1
    rw [pureState_mulVec_dot ψ hψ, Complex.one_re]
  linarith
