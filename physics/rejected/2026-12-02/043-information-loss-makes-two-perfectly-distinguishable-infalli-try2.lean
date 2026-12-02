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

/-- Hilbert-Schmidt overlap `Re Tr(ρ σ)`. For two density matrices it is `0` exactly
when they have orthogonal supports, i.e. when one measurement tells them apart
with certainty. -/
def overlap {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (ρ * σ).trace.re

/-- Two orthogonal (perfectly distinguishable) normalised infalling pure states
whose final radiation states overlap, so they can no longer be told apart with
certainty. -/
def Result (w : World) : Prop :=
  ∃ φ χ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 ∧ star χ ⬝ᵥ χ = 1 ∧ star φ ⬝ᵥ χ = 0 ∧
    0 < overlap (w.evap (pureState φ)) (w.evap (pureState χ))

-- @@ Proof
open Matrix
open scoped ComplexOrder

/-! ### An explicit orthonormal basis containing a given unit vector -/

def hhW {n : ℕ} (ψ : Fin n → ℂ) (i0 : Fin n) : Fin n → ℂ := ψ - Pi.single i0 1

def hhT {n : ℕ} (ψ : Fin n → ℂ) (i0 : Fin n) : ℂ := 1 - star (ψ i0)

def hhU {n : ℕ} (ψ : Fin n → ℂ) (i0 : Fin n) (k : Fin n) : Fin n → ℂ :=
  Pi.single k 1 - (star (hhW ψ i0 k) * (hhT ψ i0)⁻¹) • hhW ψ i0

theorem star_single_one {n : ℕ} (k : Fin n) :
    star (Pi.single k (1:ℂ) : Fin n → ℂ) = Pi.single k 1 := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem hhW_dot {n : ℕ} (ψ : Fin n → ℂ) (i0 : Fin n) (hψ : star ψ ⬝ᵥ ψ = 1) :
    star (hhW ψ i0) ⬝ᵥ hhW ψ i0 = hhT ψ i0 + star (hhT ψ i0) := by
  unfold hhW hhT
  simp only [star_sub, star_single_one, sub_dotProduct, dotProduct_sub, hψ, dotProduct_single,
    single_dotProduct, Pi.single_eq_same, Pi.star_apply, Pi.sub_apply, star_one, star_star,
    mul_one, one_mul]
  ring

theorem hhT_inv {n : ℕ} (ψ : Fin n → ℂ) (i0 : Fin n) :
    (hhT ψ i0)⁻¹ * star (hhT ψ i0)⁻¹ * (hhT ψ i0 + star (hhT ψ i0))
      = (hhT ψ i0)⁻¹ + star (hhT ψ i0)⁻¹ := by
  generalize hhT ψ i0 = τ
  rcases eq_or_ne τ 0 with h | h
  · subst h; simp
  · have ht : τ * τ⁻¹ = 1 := mul_inv_cancel₀ h
    have hst : star τ * star τ⁻¹ = 1 := by rw [← star_mul', ht, star_one]
    linear_combination (star τ⁻¹) * ht + τ⁻¹ * hst

theorem hhU_dot {n : ℕ} (ψ : Fin n → ℂ) (i0 : Fin n) (hψ : star ψ ⬝ᵥ ψ = 1) (k l : Fin n) :
    star (hhU ψ i0 k) ⬝ᵥ hhU ψ i0 l = if k = l then 1 else 0 := by
  have hs := hhW_dot ψ i0 hψ
  have hinv := hhT_inv ψ i0
  unfold hhU
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    simp only [star_sub, star_smul, star_single_one, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_single, single_dotProduct,
      Pi.star_apply, Pi.sub_apply, Pi.smul_apply, star_mul', star_star, hs, mul_one, one_mul,
      Pi.single_eq_same]
    linear_combination (hhW ψ i0 k * star (hhW ψ i0 k)) * hinv
  · rw [if_neg hkl]
    simp only [star_sub, star_smul, star_single_one, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_single, single_dotProduct,
      Pi.star_apply, Pi.sub_apply, Pi.smul_apply, star_mul', star_star, hs, mul_one, one_mul,
      Pi.single_eq_of_ne hkl, Pi.single_eq_of_ne (Ne.symm hkl)]
    linear_combination (hhW ψ i0 k * star (hhW ψ i0 l)) * hinv

theorem hhU_self {n : ℕ} (ψ : Fin n → ℂ) (i0 : Fin n) (hψ : star ψ ⬝ᵥ ψ = 1) :
    hhU ψ i0 i0 = ψ := by
  have hw0 : star (hhW ψ i0 i0) = - hhT ψ i0 := by
    simp [hhW, hhT]
  rcases eq_or_ne (hhT ψ i0) 0 with h | h
  · have hw : hhW ψ i0 = 0 := by
      have h1 := hhW_dot ψ i0 hψ
      rw [h, star_zero, add_zero] at h1
      exact dotProduct_star_self_eq_zero.mp h1
    have h2 : ψ - Pi.single i0 1 = 0 := hw
    unfold hhU
    rw [hw, smul_zero, sub_zero]
    exact (sub_eq_zero.mp h2).symm
  · unfold hhU
    rw [hw0, neg_mul, mul_inv_cancel₀ h, neg_smul, one_smul, sub_neg_eq_add]
    unfold hhW
    abel

/-! ### Pure states -/

theorem pureState_psd {n : ℕ} (v : Fin n → ℂ) : (pureState v).PosSemidef := by
  have h : pureState v =
      (Matrix.of fun (_ : Fin 1) j => star (v j))ᴴ * Matrix.of fun (_ : Fin 1) j => star (v j) := by
    ext i j
    simp [pureState, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

theorem pureState_trace {n : ℕ} (v : Fin n → ℂ) : (pureState v).trace = star v ⬝ᵥ v := by
  unfold pureState
  rw [trace_vecMulVec, dotProduct_comm]

/-! ### Purity bounds -/

theorem purity_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    purity A = ∑ i, ∑ j, Complex.normSq (A i j) := by
  unfold purity
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hA.apply j i]
  simp [Complex.mul_re, Complex.normSq_apply]

theorem normSq_le_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (i j : Fin n) :
    Complex.normSq (A i j) ≤ (A i i).re * (A j j).re := by
  have hH := hA.isHermitian
  have hdet : (A.submatrix ![i, j] ![i, j]).det = A i i * A j j - A i j * A j i := by
    rw [Matrix.det_fin_two]; simp
  have h := (hA.submatrix ![i, j]).det_nonneg
  rw [hdet, ← hH.apply j i] at h
  have hi : (A i i).im = 0 := by
    have h1 := congrArg Complex.im (hH.apply i i)
    simp at h1
    linarith
  have hj : (A j j).im = 0 := by
    have h1 := congrArg Complex.im (hH.apply j j)
    simp at h1
    linarith
  have h2 := (Complex.le_def.mp h).1
  simp [Complex.mul_re, hi, hj] at h2
  nlinarith [Complex.normSq_apply (A i j), h2]

theorem purity_le_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    purity A ≤ A.trace.re ^ 2 := by
  rw [purity_eq_sum A hA.isHermitian]
  have e2 : A.trace.re ^ 2 = ∑ i, ∑ j, (A i i).re * (A j j).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    rw [sq, Finset.sum_mul_sum]
  rw [e2]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => normSq_le_diag A hA i j

theorem purity_ge {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.IsHermitian)
    (htr : S.trace.re = n) : (n : ℝ) ≤ purity S := by
  rw [purity_eq_sum S hS]
  have h1 : ∑ i, (S i i).re ^ 2 ≤ ∑ i, ∑ j, Complex.normSq (S i j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : Complex.normSq (S i i) ≤ ∑ j, Complex.normSq (S i j) :=
      Finset.single_le_sum (f := fun j => Complex.normSq (S i j))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    have h3 : (S i i).re ^ 2 ≤ Complex.normSq (S i i) := by
      rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg (S i i).im]
    linarith
  have h4 : ∑ i, (2 * (S i i).re - 1) ≤ ∑ i, (S i i).re ^ 2 :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg ((S i i).re - 1)]
  have h5 : ∑ i, (2 * (S i i).re - 1) = 2 * S.trace.re - n := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Matrix.trace]
  linarith

/-! ### Dimension counting -/

theorem count_lemma {n : ℕ} (σ : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hpsd : ∀ k, (σ k).PosSemidef) (htr : ∀ k, (σ k).trace = 1)
    (hoff : ∀ k l, k ≠ l → overlap (σ k) (σ l) ≤ 0) (k0 : Fin n) :
    1 ≤ purity (σ k0) := by
  have hSH : (∑ k, σ k).IsHermitian :=
    Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℂ => M.IsHermitian)
      (fun a b ha hb => ha.add hb)
      isHermitian_zero (fun k _ => (hpsd k).isHermitian)
  have hStr : (∑ k, σ k).trace.re = n := by
    rw [Matrix.trace_sum]
    simp [htr]
  have hlow := purity_ge (∑ k, σ k) hSH hStr
  have hexp : purity (∑ k, σ k) = ∑ k, ∑ l, overlap (σ k) (σ l) := by
    unfold purity overlap
    rw [Finset.sum_mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_sum, Complex.re_sum]
  have hrow : ∀ k, ∑ l, overlap (σ k) (σ l) ≤ purity (σ k) := by
    intro k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hneg : ∑ l ∈ Finset.univ.erase k, overlap (σ k) (σ l) ≤ 0 :=
      Finset.sum_nonpos fun l hl => hoff k l (Finset.ne_of_mem_erase hl).symm
    have hpo : purity (σ k) = overlap (σ k) (σ k) := rfl
    linarith
  have hup : ∀ k, purity (σ k) ≤ 1 := by
    intro k
    have h1 := purity_le_sq (σ k) (hpsd k)
    rwa [htr k, Complex.one_re, one_pow] at h1
  have h1 : ∑ k, (1 - purity (σ k)) = n - ∑ k, purity (σ k) := by
    rw [Finset.sum_sub_distrib]; simp
  have h2 : 1 - purity (σ k0) ≤ ∑ k, (1 - purity (σ k)) :=
    Finset.single_le_sum (f := fun k => 1 - purity (σ k))
      (fun k _ => by linarith [hup k]) (Finset.mem_univ k0)
  have hsum2 : ∑ k, ∑ l, overlap (σ k) (σ l) ≤ ∑ k, purity (σ k) :=
    Finset.sum_le_sum fun k _ => hrow k
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨ψ, hψ, hlt⟩ := hw
  by_contra hR
  unfold Result at hR
  push_neg at hR
  obtain ⟨i0⟩ : Nonempty (Fin w.n) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct]
    rw [hψ] at h0
    exact one_ne_zero h0
  have hdot := hhU_dot ψ i0 hψ
  have key : 1 ≤ purity (w.evap (pureState (hhU ψ i0 i0))) :=
    count_lemma (fun k => w.evap (pureState (hhU ψ i0 k)))
      (fun k => w.pos_pres _ (pureState_psd _))
      (fun k => by
        show (w.evap (pureState (hhU ψ i0 k))).trace = 1
        rw [w.trace_pres, pureState_trace, hdot, if_pos rfl])
      (fun k l hkl => hR (hhU ψ i0 k) (hhU ψ i0 l)
        (by rw [hdot, if_pos rfl]) (by rw [hdot, if_pos rfl]) (by rw [hdot, if_neg hkl]))
      i0
  rw [hhU_self ψ i0 hψ] at key
  linarith

/-! ### A unitary qubit world keeps orthogonal states distinguishable -/

def idWorld : World where
  n := 2
  evap := LinearMap.id
  trace_pres := fun _ => rfl
  pos_pres := fun _ h => h

theorem overlap_pure {n : ℕ} (φ χ : Fin n → ℂ) (h : star φ ⬝ᵥ χ = 0) :
    overlap (pureState φ) (pureState χ) = 0 := by
  have e : (pureState φ * pureState χ).trace = (star φ ⬝ᵥ χ) * ∑ i, φ i * star (χ i) := by
    simp only [pureState, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
      dotProduct, Pi.star_apply, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  unfold overlap
  rw [e, h, zero_mul, Complex.zero_re]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨idWorld, ?_⟩
  rintro ⟨φ, χ, -, -, h, hpos⟩
  have h0 : overlap (idWorld.evap (pureState φ)) (idWorld.evap (pureState χ)) = 0 :=
    overlap_pure φ χ h
  linarith
