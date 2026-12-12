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

/-- Random-unitary processing: apply the unitary `U k` with probability `p k`. -/
def randomUnitary {N : ℕ} (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k, (p k : ℂ) • (U k * ρ * star (U k))

/-- No random-unitary operation on the radiation reverses evaporation. -/
def Result (w : World) : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix (Fin w.n) (Fin w.n) ℂ),
    (∀ k, 0 ≤ p k) → ∑ k, p k = 1 → (∀ k, star (U k) * U k = 1) →
    ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, randomUnitary m p U (w.evap ρ) ≠ ρ

-- @@ Proof
open Matrix
open scoped ComplexOrder

lemma pure_psd {N : ℕ} (ψ : Fin N → ℂ) : (pureState ψ).PosSemidef := by
  have h : pureState ψ =
      (Matrix.of fun (_ : Fin 1) (j : Fin N) => star (ψ j))ᴴ *
        Matrix.of fun (_ : Fin 1) (j : Fin N) => star (ψ j) := by
    ext i j
    simp [pureState, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_one]
  rw [h]
  first
  | exact posSemidef_conjTranspose_mul_self _
  | exact PosSemidef.conjTranspose_mul_self _

lemma purity_pure {N : ℕ} (ψ : Fin N → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    purity (pureState ψ) = 1 := by
  have e : (pureState ψ * pureState ψ).trace = (star ψ ⬝ᵥ ψ) * (star ψ ⬝ᵥ ψ) := by
    simp only [pureState, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
      dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold purity
  rw [e, h, one_mul, Complex.one_re]

lemma re_trace_ctm_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ (Mᴴ * M).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  first
  | (rw [show star (M j i) * M j i = ((Complex.normSq (M j i) : ℝ) : ℂ) by
        rw [mul_comm]; exact Complex.mul_conj (M j i), Complex.ofReal_re]
     exact Complex.normSq_nonneg _)
  | (simp [Complex.mul_re]
     nlinarith [mul_self_nonneg (M j i).re, mul_self_nonneg (M j i).im])

lemma re_trace_mul_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    2 * (X * Y).trace.re ≤ (X * X).trace.re + (Y * Y).trace.re := by
  have h0 := re_trace_ctm_nonneg (X - Y)
  rw [conjTranspose_sub, hX, hY] at h0
  have e : ((X - Y) * (X - Y)).trace
      = (X * X).trace - (X * Y).trace - ((Y * X).trace - (Y * Y).trace) := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
  rw [e, Matrix.trace_mul_comm Y X] at h0
  simp only [Complex.sub_re] at h0
  linarith

lemma conj_herm {N : ℕ} (σ U : Matrix (Fin N) (Fin N) ℂ) (hσ : σᴴ = σ) :
    (U * σ * star U)ᴴ = U * σ * star U := by
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hσ,
    Matrix.mul_assoc]

lemma conj_sq_trace {N : ℕ} (σ U : Matrix (Fin N) (Fin N) ℂ) (hU : star U * U = 1) :
    ((U * σ * star U) * (U * σ * star U)).trace = (σ * σ).trace := by
  have e : (U * σ * star U) * (U * σ * star U) = U * (σ * σ) * star U := by
    calc (U * σ * star U) * (U * σ * star U) = U * σ * (star U * U) * σ * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (σ * σ) * star U := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm (U * (σ * σ)) (star U), ← Matrix.mul_assoc (star U) U (σ * σ),
    hU, Matrix.one_mul]

lemma purity_mix {N : ℕ} (m : ℕ) (c : Fin m → ℝ) (X : Fin m → Matrix (Fin N) (Fin N) ℂ) :
    purity (∑ k, (c k : ℂ) • X k) = ∑ k, ∑ l, c k * c l * (X k * X l).trace.re := by
  unfold purity
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw m p U hp hsum hU
  obtain ⟨ψ, hψ, hlt⟩ := hw
  refine ⟨pureState ψ, fun heq => ?_⟩
  have hpos := w.pos_pres _ (pure_psd ψ)
  have h1 := purity_pure ψ hψ
  generalize w.evap (pureState ψ) = σ at heq hlt hpos
  have hσ : σᴴ = σ := hpos.isHermitian
  have hpair : ∀ k l,
      ((U k * σ * star (U k)) * (U l * σ * star (U l))).trace.re ≤ purity σ := by
    intro k l
    have h := re_trace_mul_le _ _ (conj_herm σ (U k) hσ) (conj_herm σ (U l) hσ)
    rw [conj_sq_trace σ (U k) (hU k), conj_sq_trace σ (U l) (hU l)] at h
    unfold purity
    linarith
  have h2 : purity (randomUnitary m p U σ)
      = ∑ k, ∑ l, p k * p l * ((U k * σ * star (U k)) * (U l * σ * star (U l))).trace.re :=
    purity_mix m p (fun k => U k * σ * star (U k))
  rw [← heq, h2] at h1
  have hle : ∑ k, ∑ l, p k * p l * ((U k * σ * star (U k)) * (U l * σ * star (U l))).trace.re
      ≤ ∑ k, ∑ l, p k * p l * purity σ :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hpair k l) (mul_nonneg (hp k) (hp l))
  have hin : ∀ k, ∑ l, p k * p l * purity σ = p k * purity σ := by
    intro k
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
  have hs : ∑ k, ∑ l, p k * p l * purity σ = purity σ := by
    simp only [hin]
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith

/-- A world without information loss, of dimension `k`. -/
def idWorld (k : ℕ) : World where
  n := k
  evap := LinearMap.id
  trace_pres := fun _ => rfl
  pos_pres := fun _ h => h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨idWorld 2, fun h => ?_⟩
  obtain ⟨ρ, hρ⟩ := h 1 (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => by simp)
  apply hρ
  have e : (idWorld 2).evap ρ = ρ := rfl
  simp [e, randomUnitary]
