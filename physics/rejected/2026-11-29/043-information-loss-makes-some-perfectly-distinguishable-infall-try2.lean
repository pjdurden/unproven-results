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

/-- Two perfectly distinguishable infalling configurations (positive operators with
orthogonal supports, `ρ * τ = 0`) whose final radiation states overlap. -/
def Result (w : World) : Prop :=
  ∃ ρ τ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ τ.PosSemidef ∧ ρ * τ = 0 ∧
    (w.evap ρ * w.evap τ).trace ≠ 0

-- @@ Proof
open Matrix
open scoped ComplexOrder

lemma pure_herm {n : ℕ} (v : Fin n → ℂ) : (pureState v)ᴴ = pureState v := by
  first
  | (unfold pureState; rw [Matrix.conjTranspose_vecMulVec, star_star])
  | (ext i j; simp [pureState, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm])

lemma pure_idem {n : ℕ} (v : Fin n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    pureState v * pureState v = pureState v := by
  have hs : ∑ k, star (v k) * v k = 1 := by
    simpa only [dotProduct, Pi.star_apply] using hv
  ext i j
  simp only [pureState, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  calc ∑ k, v i * star (v k) * (v k * star (v j))
        = v i * (∑ k, star (v k) * v k) * star (v j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
    _ = v i * star (v j) := by rw [hs, mul_one]

lemma pure_psd {n : ℕ} (v : Fin n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    (pureState v).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (pureState v)
  rwa [pure_herm, pure_idem v hv] at h

lemma compl_psd {n : ℕ} (v : Fin n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    (1 - pureState v).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - pureState v)
  have e : (1 - pureState v)ᴴ * (1 - pureState v) = 1 - pureState v := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, pure_herm]
    simp only [sub_mul, mul_sub, one_mul, mul_one, pure_idem v hv, sub_self, sub_zero]
  rwa [e] at h

lemma proj_mul_compl {n : ℕ} (v : Fin n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    pureState v * (1 - pureState v) = 0 := by
  rw [mul_sub, mul_one, pure_idem v hv, sub_self]

lemma trace_pure {n : ℕ} (v : Fin n → ℂ) : (pureState v).trace = star v ⬝ᵥ v := by
  first
  | (simp only [pureState, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct,
      Pi.star_apply]
     exact Finset.sum_congr rfl (fun i _ => mul_comm _ _))
  | (simp [pureState, Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm])

lemma tr_sq_le {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σ.PosSemidef)
    (h1 : σ.trace = 1) : ((σ * σ).trace).re ≤ 1 := by
  have key : ∀ i j, (σ i j * σ j i).re ≤ (σ i i * σ j j).re := by
    intro i j
    have h := (hσ.submatrix ![i, j]).det_nonneg
    rw [Matrix.det_fin_two] at h
    have h' : (0:ℂ) ≤ σ i i * σ j j - σ i j * σ j i := h
    have := (Complex.le_def.mp h').1
    rw [Complex.zero_re, Complex.sub_re] at this
    linarith
  have hexp : (σ * σ).trace = ∑ i, ∑ j, σ i j * σ j i := by
    first
    | rfl
    | simp [Matrix.trace, Matrix.mul_apply]
  have h1' : σ.trace * σ.trace = ∑ i, ∑ j, σ i i * σ j j := by
    show (∑ i, σ i i) * (∑ j, σ j j) = _
    rw [Finset.sum_mul_sum]
  have hle : ((σ * σ).trace).re ≤ (σ.trace * σ.trace).re := by
    rw [hexp, h1']
    simp only [Complex.re_sum]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key i j))
  rw [h1] at hle
  simpa using hle

lemma single_unit {n : ℕ} (k : Fin n) :
    star (Pi.single k (1:ℂ) : Fin n → ℂ) ⬝ᵥ (Pi.single k (1:ℂ) : Fin n → ℂ) = 1 := by
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ k) h

lemma sum_single_pure (n : ℕ) :
    ∑ k : Fin n, pureState (Pi.single k (1:ℂ) : Fin n → ℂ) = 1 := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      simp [pureState, Matrix.vecMulVec_apply]
    · simp [pureState, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.one_apply, h, Ne.symm h]
  · intro b _ hb
    simp [pureState, Matrix.vecMulVec_apply, Pi.single_apply, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨ψ, hψ, hlt⟩ := h
  by_contra hR
  unfold Result at hR
  have H : ∀ ρ τ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → τ.PosSemidef →
      ρ * τ = 0 → (w.evap ρ * w.evap τ).trace = 0 := by
    intro ρ τ hρ hτ h0
    by_contra hne
    exact hR ⟨ρ, τ, hρ, hτ, h0, hne⟩
  -- step 2: the key identity for unit vectors
  have key : ∀ v : Fin w.n → ℂ, star v ⬝ᵥ v = 1 →
      (w.evap (pureState v) * w.evap 1).trace
        = (w.evap (pureState v) * w.evap (pureState v)).trace := by
    intro v hv
    have h := H _ _ (pure_psd v hv) (compl_psd v hv) (proj_mul_compl v hv)
    rw [map_sub, mul_sub, Matrix.trace_sub, sub_eq_zero] at h
    exact h
  -- step 4: sum over the standard basis
  have hM : ∑ k, w.evap (pureState (Pi.single k (1:ℂ) : Fin w.n → ℂ)) = w.evap 1 := by
    rw [← map_sum, sum_single_pure]
  have hMM : (w.evap 1 * w.evap 1).trace
      = ∑ k, (w.evap (pureState (Pi.single k (1:ℂ) : Fin w.n → ℂ))
              * w.evap (pureState (Pi.single k (1:ℂ) : Fin w.n → ℂ))).trace := by
    calc (w.evap 1 * w.evap 1).trace
          = ((∑ k, w.evap (pureState (Pi.single k (1:ℂ) : Fin w.n → ℂ))) * w.evap 1).trace := by
            rw [hM]
      _ = ∑ k, (w.evap (pureState (Pi.single k (1:ℂ) : Fin w.n → ℂ)) * w.evap 1).trace := by
            rw [Finset.sum_mul, Matrix.trace_sum]
      _ = _ := Finset.sum_congr rfl (fun k _ => key _ (single_unit k))
  have hle : ((w.evap 1 * w.evap 1).trace).re ≤ (w.n : ℝ) := by
    rw [hMM, Complex.re_sum]
    calc ∑ k, ((w.evap (pureState (Pi.single k (1:ℂ) : Fin w.n → ℂ))
              * w.evap (pureState (Pi.single k (1:ℂ) : Fin w.n → ℂ))).trace).re
          ≤ ∑ _k : Fin w.n, (1:ℝ) :=
            Finset.sum_le_sum (fun k _ => tr_sq_le _
              (w.pos_pres _ (pure_psd _ (single_unit k)))
              ((w.trace_pres _).trans ((trace_pure _).trans (single_unit k))))
      _ = (w.n : ℝ) := by simp
  have htrM : (w.evap 1).trace = (w.n : ℂ) := by
    rw [w.trace_pres, Matrix.trace_one, Fintype.card_fin]
  -- step 5: M = 1
  have hMpsd : (w.evap 1).PosSemidef := by
    apply w.pos_pres
    first
    | exact Matrix.PosSemidef.one
    | exact Matrix.posSemidef_one
  have hMeq : w.evap 1 = 1 := by
    have hh : (w.evap 1)ᴴ = w.evap 1 := hMpsd.isHermitian
    have hH : (w.evap 1 - 1)ᴴ = w.evap 1 - 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh]
    have hnn := (Matrix.posSemidef_conjTranspose_mul_self (w.evap 1 - 1)).trace_nonneg
    have hexp : ((w.evap 1 - 1)ᴴ * (w.evap 1 - 1)).trace
        = (w.evap 1 * w.evap 1).trace - 2 * (w.evap 1).trace + (w.n : ℂ) := by
      rw [hH]
      simp only [sub_mul, mul_sub, mul_one, one_mul, Matrix.trace_sub, Matrix.trace_one,
        Fintype.card_fin]
      ring
    have hre : (((w.evap 1 - 1)ᴴ * (w.evap 1 - 1)).trace).re ≤ 0 := by
      rw [hexp, htrM]
      have e2 : (w.evap 1 * w.evap 1).trace - 2 * (w.n : ℂ) + (w.n : ℂ)
          = (w.evap 1 * w.evap 1).trace - (w.n : ℂ) := by ring
      rw [e2, Complex.sub_re, Complex.natCast_re]
      linarith
    have h0 : ((w.evap 1 - 1)ᴴ * (w.evap 1 - 1)).trace = 0 := by
      obtain ⟨h1, h2⟩ := Complex.le_def.mp hnn
      simp only [Complex.zero_re, Complex.zero_im] at h1 h2
      apply Complex.ext
      · simp only [Complex.zero_re]
        linarith
      · simp only [Complex.zero_im]
        linarith
    exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)
  -- step 6: contradiction
  have hk := key ψ hψ
  rw [hMeq, Matrix.mul_one, w.trace_pres, trace_pure, hψ] at hk
  unfold purity at hlt
  rw [← hk, Complex.one_re] at hlt
  exact lt_irrefl _ hlt

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  unfold Result
  rintro ⟨ρ, τ, _, _, h0, hne⟩
  apply hne
  show (ρ * τ).trace = 0
  rw [h0, Matrix.trace_zero]
