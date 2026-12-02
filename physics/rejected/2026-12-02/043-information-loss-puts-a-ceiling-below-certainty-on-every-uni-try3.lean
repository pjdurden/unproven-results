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

/-- Expectation value `Re ⟨x| A |x⟩` of the operator `A` in the state vector `x`. -/
def expVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

/-- `A` has nonnegative expectation value in every normalised state. -/
def NonnegObs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x : Fin n → ℂ, star x ⬝ᵥ x = 1 → 0 ≤ expVal A x

/-- A later process that is linear, unital and positive: it exports no entropy.
Unitary evolutions and random mixtures of them are examples. Trace preservation
is not required. -/
def UnitalPositive {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  D 1 = 1 ∧ ∀ A, NonnegObs A → NonnegObs (D A)

/-- Some normalised infalling pure state has radiation that no unital positive
post-processing can bring above a fixed probability `c < 1` of passing any
pure-state test. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∃ c : ℝ, c < 1 ∧
    ∀ D : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
      UnitalPositive D → ∀ χ : Fin w.n → ℂ, star χ ⬝ᵥ χ = 1 →
        expVal (D (w.evap (pureState ψ))) χ ≤ c

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem ps_psd {n : ℕ} (x : Fin n → ℂ) : (pureState x).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star x

theorem ps_herm {n : ℕ} (x : Fin n → ℂ) : (pureState x)ᴴ = pureState x := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star]
  ring

theorem trace_mul_ps {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    (A * pureState x).trace = star x ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ps_mulVec {n : ℕ} (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1) :
    pureState x *ᵥ x = x := by
  funext i
  have h : (pureState x *ᵥ x) i = x i * (star x ⬝ᵥ x) := by
    simp only [Matrix.mulVec, dotProduct, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, hx, mul_one]

theorem tr_ct_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ ((Mᴴ * M).trace).re := by
  have h : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have h2 := h.trace_nonneg
  exact (Complex.le_def.mp h2).1

theorem smul_one_mulVec' {n : ℕ} (c : ℝ) (x : Fin n → ℂ) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x = (c : ℂ) • x := by
  have hd : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ => (c : ℂ)) := by
    ext a b
    by_cases h : a = b <;> simp [h, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hd]
  funext i
  rw [Matrix.mulVec_diagonal]
  rfl

theorem expVal_smul_one_sub {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1) :
    expVal ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A) x = c - expVal A x := by
  unfold expVal
  have hv : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A) *ᵥ x = (c : ℂ) • x - A *ᵥ x := by
    rw [Matrix.sub_mulVec, smul_one_mulVec']
  rw [hv, dotProduct_sub, dotProduct_smul, hx, smul_eq_mul, mul_one, Complex.sub_re,
    Complex.ofReal_re]

theorem expVal_sq_le {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σ.IsHermitian)
    (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1) : (expVal σ x) ^ 2 ≤ purity σ := by
  unfold expVal purity
  obtain ⟨a, ha⟩ : ∃ a : ℂ, star x ⬝ᵥ (σ *ᵥ x) = a := ⟨_, rfl⟩
  have h1 : (σ * pureState x).trace = a := by rw [trace_mul_ps, ha]
  have h2 : (pureState x * σ).trace = a := by
    rw [Matrix.trace_mul_comm, trace_mul_ps, ha]
  have h3 : (pureState x * pureState x).trace = 1 := by
    rw [trace_mul_ps, ps_mulVec x hx, hx]
  rw [ha]
  have hstar : star ((a.re : ℂ)) = (a.re : ℂ) := by
    first
    | exact Complex.conj_ofReal a.re
    | simp [Complex.star_def]
    | simp
  have hM : (σ - (a.re : ℂ) • pureState x)ᴴ = σ - (a.re : ℂ) • pureState x := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, ps_herm, hσ.eq, hstar]
  have h0 := tr_ct_nonneg (σ - (a.re : ℂ) • pureState x)
  rw [hM] at h0
  have hexp : ((σ - (a.re : ℂ) • pureState x) * (σ - (a.re : ℂ) • pureState x)).trace
      = (σ * σ).trace - (a.re : ℂ) * (σ * pureState x).trace
        - (a.re : ℂ) * (pureState x * σ).trace
        + (a.re : ℂ) * (a.re : ℂ) * (pureState x * pureState x).trace := by
    first
    | (simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
       ring)
    | (simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
       ring)
    | (simp [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_smul]
       ring)
  have hre : ((σ * σ).trace - (a.re : ℂ) * a - (a.re : ℂ) * a
      + (a.re : ℂ) * (a.re : ℂ) * 1).re
      = (σ * σ).trace.re - 2 * a.re * a.re + a.re * a.re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  rw [hexp, h1, h2, h3, hre] at h0
  nlinarith [h0]

theorem ps_one (ψ : Fin 1 → ℂ) (h : star ψ ⬝ᵥ ψ = 1) : pureState ψ = 1 := by
  have h1 : star (ψ 0) * ψ 0 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_one, Pi.star_apply] using h
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.one_apply_eq]
  show ψ 0 * star (ψ 0) = 1
  rw [mul_comm]
  exact h1

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨ψ, hψ, hlt⟩ := hw
  obtain ⟨σ, hσ⟩ : ∃ σ, w.evap (pureState ψ) = σ := ⟨_, rfl⟩
  have hH : σ.IsHermitian := by
    rw [← hσ]
    first
    | exact (w.pos_pres _ (ps_psd ψ)).isHermitian
    | exact (w.pos_pres _ (ps_psd ψ)).1
  rw [hσ] at hlt
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + purity σ) / 2 := ⟨_, rfl⟩
  refine ⟨ψ, hψ, c, (by rw [hc]; linarith), ?_⟩
  intro D hD χ hχ
  obtain ⟨hD1, hDpos⟩ := hD
  rw [hσ]
  have hbound : NonnegObs ((c : ℂ) • (1 : Matrix (Fin w.n) (Fin w.n) ℂ) - σ) := by
    unfold NonnegObs
    intro x hx
    rw [expVal_smul_one_sub c σ x hx]
    have hsq := expVal_sq_le σ hH x hx
    rw [hc]
    nlinarith [sq_nonneg (1 - expVal σ x)]
  have hpos := hDpos _ hbound χ hχ
  rw [map_sub, map_smul, hD1, expVal_smul_one_sub c (D σ) χ hχ] at hpos
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  rintro ⟨ψ, hψ, c, hc, h⟩
  have hU : UnitalPositive (LinearMap.id :
      Matrix (Fin unitaryWorld.n) (Fin unitaryWorld.n) ℂ →ₗ[ℂ]
        Matrix (Fin unitaryWorld.n) (Fin unitaryWorld.n) ℂ) := by
    unfold UnitalPositive
    exact ⟨rfl, fun A hA => hA⟩
  have h1 := h LinearMap.id hU ψ hψ
  have hψ1 : star (ψ : Fin 1 → ℂ) ⬝ᵥ (ψ : Fin 1 → ℂ) = 1 := hψ
  have hP : pureState (ψ : Fin 1 → ℂ) = 1 := ps_one ψ hψ1
  have key : expVal (pureState (ψ : Fin 1 → ℂ)) (ψ : Fin 1 → ℂ) = 1 := by
    unfold expVal
    rw [hP, Matrix.one_mulVec, hψ1]
    simp
  have h3 : expVal (pureState (ψ : Fin 1 → ℂ)) (ψ : Fin 1 → ℂ) ≤ c := h1
  linarith
