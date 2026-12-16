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

/-- Some normalised pure state `φ` of the final radiation is never produced:
no physical state `ρ` of the infalling matter, pure or mixed, evaporates to `|φ⟩⟨φ|`. -/
def Result (w : World) : Prop :=
  ∃ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 ∧
    ∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → w.evap ρ ≠ pureState φ

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem star_dp {n : ℕ} (u v : Fin n → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]

theorem pure_mul {n : ℕ} (v u : Fin n → ℂ) :
    pureState v * pureState u = (star v ⬝ᵥ u) • vecMulVec v (star u) := by
  ext i j
  simp only [pureState, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, dotProduct, Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem outer_trace {n : ℕ} (v u : Fin n → ℂ) :
    (vecMulVec v (star u)).trace = star u ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem pure_trace {n : ℕ} (v : Fin n → ℂ) :
    (pureState v).trace = star v ⬝ᵥ v := outer_trace v v

theorem pure_smul {n : ℕ} (a : ℂ) (v : Fin n → ℂ) :
    pureState (a • v) = (star a * a) • pureState v := by
  ext i j
  simp only [pureState, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, star_mul, Matrix.smul_apply]
  ring

theorem pure_psd {n : ℕ} (v : Fin n → ℂ) : (pureState v).PosSemidef := by
  unfold pureState
  exact posSemidef_vecMulVec_self_star v

theorem dot_self {n : ℕ} (v : Fin n → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ star v ⬝ᵥ v = (r : ℂ) ∧ (r = 0 → v = 0) := by
  refine ⟨∑ i, Complex.normSq (v i),
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _, ?_, ?_⟩
  · rw [Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ =>
      (Complex.normSq_eq_conj_mul_self (z := v i)).symm
  · intro h
    funext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Complex.normSq_nonneg (v i))).mp h i (Finset.mem_univ i))

open scoped MatrixOrder in
/-- A positive matrix has a factorisation `B† B`. -/
theorem psd_factor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, M = Bᴴ * B := by
  first
  | exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  | exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (Matrix.nonneg_iff_posSemidef.mpr hM)
  | exact ⟨CFC.sqrt M, by
      rw [← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg M).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self M hM.nonneg]⟩
  | (have hH := hM.isHermitian
     have h := hH.spectral_theorem
     have hd : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℂ)
         = (diagonal fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))ᴴ
           * (diagonal fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) := by
       rw [diagonal_conjTranspose, diagonal_mul_diagonal]
       congr 1
       funext i
       simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
     simp only [Unitary.conjStarAlgAut_apply] at h
     rw [hd] at h
     exact ⟨(diagonal fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))
         * star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ),
       h.trans (by
         simp [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
           Matrix.mul_assoc])⟩)

/-- Induction over the positive cone: it is generated by the matrices `|v⟩⟨v|`. -/
theorem psd_ind {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ → Prop) (h0 : S 0)
    (hadd : ∀ A B, S A → S B → S (A + B)) (hp : ∀ v, S (pureState v))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) : S M := by
  obtain ⟨B, hB⟩ := psd_factor M hM
  have hs : M = ∑ k, pureState (star (B k)) := by
    rw [hB]
    ext i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, pureState, Matrix.vecMulVec_apply,
      Matrix.conjTranspose_apply, Pi.star_apply, star_star]
  rw [hs]
  exact Finset.sum_induction _ S hadd h0 (fun k _ => hp _)

/-- The weight of a positive matrix outside `ψ` is nonnegative, and if it vanishes
the matrix is a multiple of `|ψ⟩⟨ψ|`. -/
theorem pure_gap {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) :
    0 ≤ (M.trace - (M * pureState ψ).trace).re ∧
      ((M.trace - (M * pureState ψ).trace).re = 0 → M = M.trace • pureState ψ) := by
  refine psd_ind (fun M => 0 ≤ (M.trace - (M * pureState ψ).trace).re ∧
      ((M.trace - (M * pureState ψ).trace).re = 0 → M = M.trace • pureState ψ))
      ?_ ?_ ?_ M hM
  · simp
  · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    have e : ((A + B).trace - ((A + B) * pureState ψ).trace).re
        = (A.trace - (A * pureState ψ).trace).re
          + (B.trace - (B * pureState ψ).trace).re := by
      rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, ← Complex.add_re]
      congr 1
      ring
    refine ⟨by rw [e]; exact add_nonneg hA hB, fun h => ?_⟩
    rw [e] at h
    have h1 := hA' (by linarith)
    have h2 := hB' (by linarith)
    rw [Matrix.trace_add, add_smul]
    exact congrArg₂ (· + ·) h1 h2
  · intro v
    have key : (pureState v).trace - (pureState v * pureState ψ).trace
        = star (v - (star ψ ⬝ᵥ v) • ψ) ⬝ᵥ (v - (star ψ ⬝ᵥ v) • ψ) := by
      rw [pure_mul, Matrix.trace_smul, outer_trace, pure_trace]
      simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, hψ, smul_eq_mul, star_dp]
      ring
    obtain ⟨r, hr0, hr, hz⟩ := dot_self (v - (star ψ ⬝ᵥ v) • ψ)
    show 0 ≤ ((pureState v).trace - (pureState v * pureState ψ).trace).re ∧
      (((pureState v).trace - (pureState v * pureState ψ).trace).re = 0 →
        pureState v = (pureState v).trace • pureState ψ)
    rw [key, hr, Complex.ofReal_re]
    refine ⟨hr0, fun h => ?_⟩
    obtain ⟨a, ha⟩ : ∃ a : ℂ, v = a • ψ := ⟨_, sub_eq_zero.mp (hz h)⟩
    have ht : (pureState v).trace = star a * a := by
      rw [ha, pure_smul, Matrix.trace_smul, pure_trace, hψ, smul_eq_mul, mul_one]
    rw [ht, ha, pure_smul]

/-- A nonzero positive matrix contains a nonzero rank-one piece. -/
theorem peel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) :
    M.PosSemidef ∧ (M = 0 ∨
      ∃ v : Fin n → ℂ, pureState v ≠ 0 ∧ (M - pureState v).PosSemidef) := by
  refine psd_ind (fun M => M.PosSemidef ∧ (M = 0 ∨
      ∃ v : Fin n → ℂ, pureState v ≠ 0 ∧ (M - pureState v).PosSemidef)) ?_ ?_ ?_ M hM
  · exact ⟨Matrix.PosSemidef.zero, Or.inl rfl⟩
  · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨hA.add hB, ?_⟩
    rcases hA' with h | ⟨v, hv, hs⟩
    · rw [h, zero_add]
      exact hB'
    · refine Or.inr ⟨v, hv, ?_⟩
      have e : A + B - pureState v = (A - pureState v) + B := by abel
      rw [e]
      exact hs.add hB
  · intro v
    refine ⟨pure_psd v, ?_⟩
    by_cases h : pureState v = 0
    · exact Or.inl h
    · refine Or.inr ⟨v, h, ?_⟩
      rw [sub_self]
      exact Matrix.PosSemidef.zero

theorem psd_scale {n : ℕ} (s : ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) (hρ : ρ.PosSemidef) :
    (((s : ℂ) * (s : ℂ)) • ρ).PosSemidef := by
  have h := hρ.conjTranspose_mul_mul_same ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
  have hs : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  have e : ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * ρ
      * ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = ((s : ℂ) * (s : ℂ)) • ρ := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [e] at h
  exact h

/-- If every pure state is an output, every positive matrix is the output of a
positive matrix. -/
theorem lift_all (w : World)
    (hsur : ∀ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 →
      ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ w.evap ρ = pureState φ)
    (M : Matrix (Fin w.n) (Fin w.n) ℂ) (hM : M.PosSemidef) :
    ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ w.evap ρ = M := by
  refine psd_ind (fun M => ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ,
    ρ.PosSemidef ∧ w.evap ρ = M) ?_ ?_ ?_ M hM
  · exact ⟨0, Matrix.PosSemidef.zero, LinearMap.map_zero _⟩
  · rintro A B ⟨ρ, hρ, h⟩ ⟨τ, hτ, h'⟩
    exact ⟨ρ + τ, hρ.add hτ, by rw [LinearMap.map_add, h, h']⟩
  · intro v
    obtain ⟨r, hr0, hr, hz⟩ := dot_self v
    rcases hr0.eq_or_lt with h | hrpos
    · have hv : pureState v = 0 := by
        rw [hz h.symm]
        ext i j
        simp [pureState, Matrix.vecMulVec_apply]
      exact ⟨0, Matrix.PosSemidef.zero, (LinearMap.map_zero _).trans hv.symm⟩
    · obtain ⟨s, t, hss, hst⟩ : ∃ s t : ℝ, s * s = r ∧ s * s * (t * t) = 1 := by
        have hne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
        refine ⟨Real.sqrt r, (Real.sqrt r)⁻¹, Real.mul_self_sqrt hrpos.le, ?_⟩
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hne, one_mul]
      have ht : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
      have hst' : (s : ℂ) * (s : ℂ) * ((t : ℂ) * (t : ℂ)) = 1 := by
        exact_mod_cast hst
      have hrs : (r : ℂ) = (s : ℂ) * (s : ℂ) := by
        rw [← hss, Complex.ofReal_mul]
      have hφ : star ((t : ℂ) • v) ⬝ᵥ ((t : ℂ) • v) = 1 := by
        rw [← pure_trace, pure_smul, ht, Matrix.trace_smul, pure_trace, hr,
          smul_eq_mul, hrs]
        linear_combination hst'
      obtain ⟨ρ, hρ, hE⟩ := hsur _ hφ
      refine ⟨((s : ℂ) * (s : ℂ)) • ρ, psd_scale s ρ hρ, ?_⟩
      rw [LinearMap.map_smul, hE, pure_smul, ht, smul_smul, hst', one_smul]

theorem poly_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (A + z • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * (A + z • (1 : Matrix (Fin n) (Fin n) ℂ))
      = Aᴴ * A + z • Aᴴ + star z • A
        + (star z * z) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
  module

/-- Every matrix is a combination of four positive ones. -/
theorem four_squares {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((A + (1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ
        * (A + (1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))
      + Complex.I • ((A + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ
        * (A + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)))
      + (-1 : ℂ) • ((A + (-1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ
        * (A + (-1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))
      + (-Complex.I) • ((A + (-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ
        * (A + (-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)))
      = (4 : ℂ) • A := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  rw [poly_expand A 1, poly_expand A Complex.I, poly_expand A (-1),
    poly_expand A (-Complex.I)]
  simp only [star_neg, star_one, hI, smul_add, smul_smul, mul_neg, neg_mul, neg_neg,
    Complex.I_mul_I, mul_one, one_mul, neg_smul, one_smul, smul_neg]
  module

theorem evap_surj (w : World)
    (hpos : ∀ M : Matrix (Fin w.n) (Fin w.n) ℂ, M.PosSemidef →
      ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ w.evap ρ = M) :
    Function.Surjective w.evap := by
  intro A
  have hB : ∀ B : Matrix (Fin w.n) (Fin w.n) ℂ, ∃ ρ, w.evap ρ = Bᴴ * B := by
    intro B
    obtain ⟨ρ, _, h⟩ := hpos _ (posSemidef_conjTranspose_mul_self B)
    exact ⟨ρ, h⟩
  obtain ⟨a, ha⟩ := hB (A + (1 : ℂ) • (1 : Matrix (Fin w.n) (Fin w.n) ℂ))
  obtain ⟨b, hb⟩ := hB (A + Complex.I • (1 : Matrix (Fin w.n) (Fin w.n) ℂ))
  obtain ⟨c, hc⟩ := hB (A + (-1 : ℂ) • (1 : Matrix (Fin w.n) (Fin w.n) ℂ))
  obtain ⟨d, hd⟩ := hB (A + (-Complex.I) • (1 : Matrix (Fin w.n) (Fin w.n) ℂ))
  have hsum : w.evap (a + Complex.I • b + (-1 : ℂ) • c + (-Complex.I) • d)
      = (4 : ℂ) • A := by
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
      LinearMap.map_smul, LinearMap.map_smul, ha, hb, hc, hd]
    exact four_squares A
  refine ⟨(1 / 4 : ℂ) • (a + Complex.I • b + (-1 : ℂ) • c + (-Complex.I) • d), ?_⟩
  have h4 : (1 / 4 : ℂ) * 4 = 1 := by norm_num
  rw [LinearMap.map_smul, hsum, smul_smul, h4, one_smul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨ψ, hψ, hlt⟩ := hw
  by_contra hcon
  have hsur : ∀ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 →
      ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ w.evap ρ = pureState φ := by
    intro φ hφ
    by_contra h
    exact hcon ⟨φ, hφ, fun ρ hρ hE => h ⟨ρ, hρ, hE⟩⟩
  have hpos := lift_all w hsur
  have hinj : Function.Injective w.evap :=
    LinearMap.injective_iff_surjective.mpr (evap_surj w hpos)
  have hσ : (w.evap (pureState ψ)).PosSemidef := w.pos_pres _ (pure_psd ψ)
  have htr : (w.evap (pureState ψ)).trace = 1 :=
    (w.trace_pres _).trans ((pure_trace ψ).trans hψ)
  obtain ⟨_, h0 | ⟨v, hv, hsub⟩⟩ := peel _ hσ
  · rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  · obtain ⟨ρ₁, p1, e1⟩ := hpos _ (pure_psd v)
    obtain ⟨ρ₂, p2, e2⟩ := hpos _ hsub
    have hsum : ρ₁ + ρ₂ = pureState ψ := by
      apply hinj
      rw [LinearMap.map_add, e1, e2]
      abel
    have hPP : pureState ψ * pureState ψ = pureState ψ := by
      have h := pure_mul ψ ψ
      rw [hψ, one_smul] at h
      exact h
    have g1 := pure_gap ψ hψ ρ₁ p1
    have g2 := pure_gap ψ hψ ρ₂ p2
    have hz : (ρ₁.trace - (ρ₁ * pureState ψ).trace).re
        + (ρ₂.trace - (ρ₂ * pureState ψ).trace).re = 0 := by
      have e : (ρ₁.trace - (ρ₁ * pureState ψ).trace)
          + (ρ₂.trace - (ρ₂ * pureState ψ).trace)
          = (ρ₁ + ρ₂).trace - ((ρ₁ + ρ₂) * pureState ψ).trace := by
        rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
        ring
      rw [← Complex.add_re, e, hsum, hPP, sub_self, Complex.zero_re]
    have h1 : ρ₁ = ρ₁.trace • pureState ψ := g1.2 (by linarith [g1.1, g2.1])
    have hvσ : pureState v = ρ₁.trace • w.evap (pureState ψ) :=
      e1.symm.trans ((congrArg w.evap h1).trans (LinearMap.map_smul w.evap _ _))
    have hc : star v ⬝ᵥ v = ρ₁.trace := by
      rw [← pure_trace, hvσ, Matrix.trace_smul, htr, smul_eq_mul, mul_one]
    have hc0 : ρ₁.trace ≠ 0 := by
      intro h
      apply hv
      rw [hvσ, h, zero_smul]
    have hsq : pureState v * pureState v = ρ₁.trace • pureState v := by
      have h := pure_mul v v
      rw [hc] at h
      exact h
    rw [hvσ] at hsq
    have ht := congrArg Matrix.trace hsq
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at ht
    have ht2 : (w.evap (pureState ψ) * w.evap (pureState ψ)).trace
        = (w.evap (pureState ψ)).trace :=
      mul_left_cancel₀ hc0 (mul_left_cancel₀ hc0 ht)
    have hp : purity (w.evap (pureState ψ)) = 1 := by
      unfold purity
      rw [ht2, htr, Complex.one_re]
    rw [hp] at hlt
    exact lt_irrefl _ hlt

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  rintro ⟨φ, _, h⟩
  exact h (pureState φ) (pure_psd φ) rfl
