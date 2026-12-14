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

/-- Probability that a detector tuned to the pure state `φ` fires on the state `ρ`. -/
def fidelity {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℝ :=
  (star φ ⬝ᵥ (ρ *ᵥ φ)).re

/-- Some infalling pure state produces radiation that every pure-state test
misidentifies with probability bounded away from zero, uniformly in the test. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∃ δ : ℝ, δ < 1 ∧
    ∀ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 → fidelity (w.evap (pureState ψ)) φ ≤ δ

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem term_id (a u : ℂ) (f : ℝ) :
    Complex.normSq (a - (f : ℂ) * u) =
      Complex.normSq a + f ^ 2 * Complex.normSq u
        - 2 * f * (a * (starRingEnd ℂ) u).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem pure_psd {n : ℕ} (ψ : Fin n → ℂ) : (pureState ψ).PosSemidef := by
  unfold pureState
  first
  | exact Matrix.posSemidef_vecMulVec_self_star ψ
  | (convert Matrix.posSemidef_self_mul_conjTranspose
        (Matrix.of fun (i : Fin n) (_ : Fin 1) => ψ i) using 1
     ext i j
     simp [vecMulVec, Matrix.mul_apply, Matrix.conjTranspose_apply])
  | (convert Matrix.PosSemidef.self_mul_conjTranspose
        (Matrix.of fun (i : Fin n) (_ : Fin 1) => ψ i) using 1
     ext i j
     simp [vecMulVec, Matrix.mul_apply, Matrix.conjTranspose_apply])

theorem purity_eq {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hH : σ.IsHermitian) :
    purity σ = ∑ i, ∑ j, Complex.normSq (σ i j) := by
  have hE : σᴴ = σ := hH
  unfold purity
  show (∑ i, (σ * σ) i i).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : σ j i = star (σ i j) := by
    have := congrFun (congrFun hE j) i
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  rw [e]
  have hs : star (σ i j) = (starRingEnd ℂ) (σ i j) := rfl
  rw [hs, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem fid_eq {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) :
    fidelity σ φ =
      ∑ i, ∑ j, (σ i j * (starRingEnd ℂ) (φ i * (starRingEnd ℂ) (φ j))).re := by
  unfold fidelity
  show (∑ i, star (φ i) * ∑ j, σ i j * φ j).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : star (φ i) = (starRingEnd ℂ) (φ i) := rfl
  rw [hs, map_mul, Complex.conj_conj]
  congr 1
  ring

theorem normSq_unit {n : ℕ} (φ : Fin n → ℂ) (h : star φ ⬝ᵥ φ = 1) :
    ∑ i, Complex.normSq (φ i) = 1 := by
  have h2 := congrArg Complex.re h
  have e : (star φ ⬝ᵥ φ).re = ∑ i, Complex.normSq (φ i) := by
    show (∑ i, star (φ i) * φ i).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : star (φ i) = (starRingEnd ℂ) (φ i) := rfl
    rw [hs, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [e, Complex.one_re] at h2
  exact h2

theorem normSq_double {n : ℕ} (φ : Fin n → ℂ) :
    ∑ i, ∑ j, Complex.normSq (φ i * (starRingEnd ℂ) (φ j)) =
      (∑ i, Complex.normSq (φ i)) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_mul, Complex.normSq_conj]

theorem fid_sq_le {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hH : σ.IsHermitian)
    (φ : Fin n → ℂ) (hφ : star φ ⬝ᵥ φ = 1) :
    fidelity σ φ ^ 2 ≤ purity σ := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = fidelity σ φ := ⟨_, rfl⟩
  rw [← hf]
  have h0 : 0 ≤ ∑ i, ∑ j,
      Complex.normSq (σ i j - (f : ℂ) * (φ i * (starRingEnd ℂ) (φ j))) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hexp : (∑ i, ∑ j,
      Complex.normSq (σ i j - (f : ℂ) * (φ i * (starRingEnd ℂ) (φ j)))) =
      (∑ i, ∑ j, Complex.normSq (σ i j))
        + f ^ 2 * (∑ i, ∑ j, Complex.normSq (φ i * (starRingEnd ℂ) (φ j)))
        - 2 * f * (∑ i, ∑ j,
            (σ i j * (starRingEnd ℂ) (φ i * (starRingEnd ℂ) (φ j))).re) := by
    first
    | (simp only [term_id, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]; done)
    | (rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
       refine Finset.sum_congr rfl fun j _ => ?_
       exact term_id _ _ _)
  rw [hexp] at h0
  have hC : (∑ i, ∑ j,
      (σ i j * (starRingEnd ℂ) (φ i * (starRingEnd ℂ) (φ j))).re) = f := by
    rw [hf, fid_eq]
  have hB : (∑ i, ∑ j, Complex.normSq (φ i * (starRingEnd ℂ) (φ j))) = 1 := by
    rw [normSq_double, normSq_unit φ hφ]
    norm_num
  rw [hC, hB, ← purity_eq σ hH] at h0
  nlinarith

theorem fid_pure {n : ℕ} (ψ : Fin n → ℂ) :
    fidelity (pureState ψ) ψ = ((star ψ ⬝ᵥ ψ) * (star ψ ⬝ᵥ ψ)).re := by
  unfold fidelity
  congr 1
  show (∑ i, star (ψ i) * ∑ j, ψ i * star (ψ j) * ψ j) =
    (∑ i, star (ψ i) * ψ i) * (∑ j, star (ψ j) * ψ j)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨ψ, hψ, hlt⟩ := h
  have hH : (w.evap (pureState ψ)).IsHermitian :=
    (w.pos_pres _ (pure_psd ψ)).isHermitian
  have hp0 : 0 ≤ purity (w.evap (pureState ψ)) := by
    rw [purity_eq _ hH]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  refine ⟨ψ, hψ, Real.sqrt (purity (w.evap (pureState ψ))), ?_, ?_⟩
  · calc Real.sqrt (purity (w.evap (pureState ψ))) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt hp0 hlt
      _ = 1 := Real.sqrt_one
  · intro φ hφ
    have hsq := fid_sq_le _ hH φ hφ
    have h1 : |fidelity (w.evap (pureState ψ)) φ| ≤
        Real.sqrt (purity (w.evap (pureState ψ))) := by
      first
      | exact Real.abs_le_sqrt hsq
      | (rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
    exact le_trans (le_abs_self _) h1

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨ψ, hψ, δ, hδ, hall⟩ := h
  have h1 := hall ψ hψ
  have h2 : fidelity (unitaryWorld.evap (pureState ψ)) ψ = 1 := by
    have e : unitaryWorld.evap (pureState ψ) = pureState ψ := rfl
    rw [e, fid_pure, hψ]
    simp
  linarith
