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

/-- Two orthogonal (perfectly distinguishable) normalised pure infalling states
whose final radiation states have nonzero Hilbert-Schmidt overlap `Tr(ρσ)`. -/
def Result (w : World) : Prop :=
  ∃ φ χ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 ∧ star χ ⬝ᵥ χ = 1 ∧ star φ ⬝ᵥ χ = 0 ∧
    (w.evap (pureState φ) * w.evap (pureState χ)).trace ≠ 0

-- @@ Proof
open Matrix
open scoped ComplexOrder

def ucol {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Fin n → ℂ := fun k => U k i

theorem ucol_dot {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    star (ucol U i) ⬝ᵥ ucol U j = (star U * U) i j := by
  simp only [ucol, dotProduct, Matrix.mul_apply, Matrix.star_apply, Pi.star_apply]

theorem sum_pure {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, pureState (ucol U i) = U * star U := by
  ext j k
  simp only [Matrix.sum_apply, pureState, vecMulVec_apply, ucol, Matrix.mul_apply,
    Matrix.star_apply, Pi.star_apply]

theorem diag_expand {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) :
    U * diagonal (fun i => (d i : ℂ)) * star U = ∑ i, (d i : ℂ) • pureState (ucol U i) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  simp only [pureState, vecMulVec_apply, ucol, Matrix.star_apply, Pi.star_apply]
  ring

theorem pure_trace {n : ℕ} (φ : Fin n → ℂ) : (pureState φ).trace = star φ ⬝ᵥ φ := by
  simp only [pureState, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pure_mul_trace {n : ℕ} (φ χ : Fin n → ℂ) :
    (pureState φ * pureState χ).trace = (star φ ⬝ᵥ χ) * (star χ ⬝ᵥ φ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState, vecMulVec_apply,
    dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem pure_psd {n : ℕ} (φ : Fin n → ℂ) : (pureState φ).PosSemidef := by
  have hA : pureState φ = (Matrix.of fun i (_ : Fin 1) => φ i) *
      (Matrix.of fun i (_ : Fin 1) => φ i)ᴴ := by
    ext i j
    simp [pureState, Matrix.mul_apply, vecMulVec_apply, Matrix.conjTranspose_apply]
  rw [hA]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem psd_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef := by
  first
  | exact Matrix.PosSemidef.one
  | exact Matrix.PosDef.one.posSemidef

theorem mul_one_swap {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (h : A * B = 1) :
    B * A = 1 := by
  first
  | exact mul_eq_one_comm.mp h
  | exact Matrix.mul_eq_one_comm.mp h
  | exact (Matrix.mul_eq_one_comm (M := A) (N := B)).mp h
  | (letI : Invertible B := Matrix.invertibleOfLeftInverse B A h
     have hB : A = ⅟B := (Matrix.invOf_eq_left_inv h).symm
     rw [hB]
     exact Matrix.mul_invOf_self B)

theorem tr_sq_le {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (h : ρ.PosSemidef) :
    (ρ * ρ).trace.re ≤ (ρ.trace * ρ.trace).re := by
  have hdet : ∀ j k, (ρ j k * ρ k j).re ≤ (ρ j j * ρ k k).re := by
    intro j k
    have hsub : (ρ.submatrix ![j, k] ![j, k]).PosSemidef := h.submatrix _
    have h2 := hsub.det_nonneg
    rw [Matrix.det_fin_two] at h2
    have h3 := (Complex.le_def.mp h2).1
    rw [Complex.zero_re, Complex.sub_re] at h3
    have h4 : 0 ≤ (ρ j j * ρ k k).re - (ρ j k * ρ k j).re := by
      first
      | exact h3
      | simpa using h3
    linarith
  have e1 : (ρ.trace * ρ.trace).re = ∑ j, ∑ k, (ρ j j * ρ k k).re := by
    unfold Matrix.trace
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum, Matrix.diag_apply]
  have e2 : (ρ * ρ).trace.re = ∑ j, ∑ k, (ρ j k * ρ k j).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [e1, e2]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hdet j k

theorem diag_sq_le {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.IsHermitian) :
    ∑ j, (S j j).re ^ 2 ≤ (S * S).trace.re := by
  have h1 : (S * S).trace.re = ∑ j, ∑ k, Complex.normSq (S j k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← hS.apply k j]
    first
    | rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    | (simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]; ring)
    | simp [Complex.normSq_apply, Complex.mul_re]
    | (simp [Complex.normSq_apply, Complex.mul_re]; ring)
  rw [h1]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (S j j).re ^ 2 ≤ Complex.normSq (S j j) := by
        rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg (S j j).im]
    _ ≤ ∑ k, Complex.normSq (S j k) :=
        Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (S j k)) (Finset.mem_univ j)

theorem tr_sq_sum {n : ℕ} (X : Fin n → Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (h : ∀ i j, i ≠ j → (X i * X j).trace = 0) :
    ((∑ i, (d i : ℂ) • X i) * (∑ i, (d i : ℂ) • X i)).trace.re
      = ∑ i, d i ^ 2 * (X i * X i).trace.re := by
  have key : ∀ i j, ((d i : ℂ) • X i * ((d j : ℂ) • X j)).trace
      = (d i : ℂ) * d j * (X i * X j).trace := by
    intro i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single i]
  · rw [key]
    first
    | (rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring)
    | (simp [Complex.mul_re, sq]; ring)
    | simp [Complex.mul_re, sq]
  · intro j _ hji
    rw [key, h i j (Ne.symm hji), mul_zero, Complex.zero_re]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem herm_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, ∃ d : Fin n → ℝ, star U * U = 1 ∧
      A = U * diagonal (fun i => (d i : ℂ)) * star U := by
  have hU1 : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    first
    | exact Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    | exact unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
    | exact Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
    | simp
  have hU2 : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    mul_one_swap _ _ hU1
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), hA.eigenvalues, hU1, ?_⟩
  first
  | exact hA.spectral_theorem
  | (show A = _ * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * _
     rw [← hA.star_mul_self_mul_eq_diagonal]
     simp only [← Matrix.mul_assoc]
     rw [hU2, Matrix.one_mul]
     simp only [Matrix.mul_assoc]
     rw [hU2, Matrix.mul_one])

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  obtain ⟨ψ, hψ, hpur⟩ := hH
  by_contra hR
  have hA : ∀ φ χ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 → star χ ⬝ᵥ χ = 1 → star φ ⬝ᵥ χ = 0 →
      (w.evap (pureState φ) * w.evap (pureState χ)).trace = 0 := by
    intro φ χ h1 h2 h3
    by_contra hne
    exact hR ⟨φ, χ, h1, h2, h3, hne⟩
  -- Step 1: diagonalise the pure state
  obtain ⟨U, d, hUU, hdiag⟩ := herm_diag (pureState ψ) (pure_psd ψ).isHermitian
  have hon : ∀ i j, star (ucol U i) ⬝ᵥ ucol U j = (1 : Matrix (Fin w.n) (Fin w.n) ℂ) i j := by
    intro i j
    rw [ucol_dot, hUU]
  have hunit : ∀ i, star (ucol U i) ⬝ᵥ ucol U i = 1 := by
    intro i
    rw [hon, Matrix.one_apply_eq]
  have horth : ∀ i j, i ≠ j → star (ucol U i) ⬝ᵥ ucol U j = 0 := by
    intro i j hij
    rw [hon, Matrix.one_apply_ne hij]
  -- Step 2: images of the basis states
  have hρtr : ∀ i, (w.evap (pureState (ucol U i))).trace = 1 := by
    intro i
    rw [w.trace_pres, pure_trace, hunit]
  have hρorth : ∀ i j, i ≠ j →
      (w.evap (pureState (ucol U i)) * w.evap (pureState (ucol U j))).trace = 0 :=
    fun i j hij => hA _ _ (hunit i) (hunit j) (horth i j hij)
  -- Step 3: purities at most one
  have hρle : ∀ i,
      (w.evap (pureState (ucol U i)) * w.evap (pureState (ucol U i))).trace.re ≤ 1 := by
    intro i
    have h := tr_sq_le _ (w.pos_pres _ (pure_psd (ucol U i)))
    rw [hρtr, one_mul, Complex.one_re] at h
    exact h
  -- Step 5: every basis state stays pure
  have hS : w.evap 1 = ∑ i, ((1 : ℝ) : ℂ) • w.evap (pureState (ucol U i)) := by
    rw [← mul_one_swap _ _ hUU, ← sum_pure, map_sum]
    simp
  have hT : (w.evap 1 * w.evap 1).trace.re =
      ∑ i, (w.evap (pureState (ucol U i)) * w.evap (pureState (ucol U i))).trace.re := by
    have h := tr_sq_sum (fun i => w.evap (pureState (ucol U i))) (fun _ => (1 : ℝ)) hρorth
    rw [hS]
    first
    | simpa using h
    | (rw [h]; simp)
  have hdiagS : ∑ j, ((w.evap 1) j j).re ^ 2 ≤ (w.evap 1 * w.evap 1).trace.re :=
    diag_sq_le _ (w.pos_pres 1 psd_one).isHermitian
  have hsumx : ∑ j, ((w.evap 1) j j).re = w.n := by
    have h1 : (w.evap 1).trace.re = w.n := by
      rw [w.trace_pres, Matrix.trace_one, Fintype.card_fin]
      simp
    rw [← h1]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  have hxn : (w.n : ℝ) ≤ ∑ j, ((w.evap 1) j j).re ^ 2 := by
    have h0 : ∑ j, (2 * ((w.evap 1) j j).re - 1) ≤ ∑ j, ((w.evap 1) j j).re ^ 2 :=
      Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (((w.evap 1) j j).re - 1)]
    have e : ∑ j, (2 * ((w.evap 1) j j).re - 1) = 2 * ∑ j, ((w.evap 1) j j).re - w.n := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    linarith
  have hsum_ge : (w.n : ℝ) ≤
      ∑ i, (w.evap (pureState (ucol U i)) * w.evap (pureState (ucol U i))).trace.re := by
    rw [← hT]
    linarith
  have heq : ∀ i,
      (w.evap (pureState (ucol U i)) * w.evap (pureState (ucol U i))).trace.re = 1 := by
    intro i
    by_contra hne
    have hlt := lt_of_le_of_ne (hρle i) hne
    have hs : ∑ j, (w.evap (pureState (ucol U j)) * w.evap (pureState (ucol U j))).trace.re
        < ∑ _j : Fin w.n, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => hρle j) ⟨i, Finset.mem_univ _, hlt⟩
    first
    | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hs
    | simp at hs
    linarith
  -- Step 6: compute both purities
  have hP : pureState ψ = ∑ i, (d i : ℂ) • pureState (ucol U i) := by
    rw [hdiag]
    exact diag_expand U d
  have hEP : w.evap (pureState ψ) = ∑ i, (d i : ℂ) • w.evap (pureState (ucol U i)) := by
    rw [hP, map_sum]
    simp only [map_smul]
  have hPorth : ∀ i j, i ≠ j → (pureState (ucol U i) * pureState (ucol U j)).trace = 0 := by
    intro i j hij
    rw [pure_mul_trace, horth i j hij, zero_mul]
  have hpurE : purity (w.evap (pureState ψ)) = ∑ i, d i ^ 2 := by
    unfold purity
    rw [hEP, tr_sq_sum (fun i => w.evap (pureState (ucol U i))) d hρorth]
    exact Finset.sum_congr rfl fun i _ => by rw [heq i, mul_one]
  have hpurP : (pureState ψ * pureState ψ).trace.re = ∑ i, d i ^ 2 := by
    rw [hP, tr_sq_sum (fun i => pureState (ucol U i)) d hPorth]
    refine Finset.sum_congr rfl fun i _ => ?_
    first
    | rw [pure_mul_trace, hunit, mul_one, Complex.one_re, mul_one]
    | simp [pure_mul_trace, hunit]
  have hpure1 : (pureState ψ * pureState ψ).trace.re = 1 := by
    rw [pure_mul_trace, hψ, mul_one, Complex.one_re]
  rw [hpurE] at hpur
  linarith

def idWorld (k : ℕ) : World where
  n := k
  evap := LinearMap.id
  trace_pres := fun _ => rfl
  pos_pres := fun _ h => h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨idWorld 2, ?_⟩
  rintro ⟨φ, χ, -, -, h0, hne⟩
  apply hne
  show (pureState φ * pureState χ).trace = 0
  rw [pure_mul_trace, h0, zero_mul]
