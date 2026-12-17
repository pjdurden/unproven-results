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

/-- Purity defect of the radiation produced from the (unnormalised) infalling
vector `v`: `Tr(evap(|v⟩⟨v|)²) - ⟨v|v⟩²`. For `v ≠ 0` it vanishes exactly when
the radiation from the pure state `v/‖v‖` has purity one. -/
def purityDefect (w : World) (v : Fin w.n → ℂ) : ℂ :=
  (w.evap (pureState v) * w.evap (pureState v)).trace - (star v ⬝ᵥ v) ^ 2

/-- There is a normalised infalling state `ψ` such that, along every real line of
superpositions `ψ + t φ`, only finitely many members evaporate to pure radiation. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
    ∀ φ : Fin w.n → ℂ, {t : ℝ | purityDefect w (ψ + (t : ℂ) • φ) = 0}.Finite

-- @@ Proof
open Matrix

theorem star_ofReal_eq (t : ℝ) : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t

theorem pureState_line {n : ℕ} (ψ φ : Fin n → ℂ) (t : ℝ) :
    pureState (ψ + (t : ℂ) • φ) =
      pureState ψ + (t : ℂ) • (vecMulVec ψ (star φ) + vecMulVec φ (star ψ))
        + ((t : ℂ) ^ 2) • pureState φ := by
  have hs := star_ofReal_eq t
  ext i j
  simp only [pureState, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, star_add, star_mul', star_smul, hs]
  ring

theorem dot_line {n : ℕ} (ψ φ : Fin n → ℂ) (t : ℝ) :
    star (ψ + (t : ℂ) • φ) ⬝ᵥ (ψ + (t : ℂ) • φ) =
      star ψ ⬝ᵥ ψ + (t : ℂ) * (star ψ ⬝ᵥ φ + star φ ⬝ᵥ ψ)
        + (t : ℂ) ^ 2 * (star φ ⬝ᵥ φ) := by
  have hs := star_ofReal_eq t
  first
    | (simp only [star_add, star_smul, hs, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]; ring1)
    | (simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
        star_add, star_mul', hs, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl (fun i _ => by ring))

theorem trace_sq_line {n : ℕ} (a b c : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    ((a + s • b + s ^ 2 • c) * (a + s • b + s ^ 2 • c)).trace =
      (a * a).trace + s * ((a * b).trace + (b * a).trace)
      + s ^ 2 * ((a * c).trace + (b * b).trace + (c * a).trace)
      + s ^ 3 * ((b * c).trace + (c * b).trace) + s ^ 4 * (c * c).trace := by
  first
    | (simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]; ring1)
    | (simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, smul_smul]; ring1)

theorem evap_line (w : World) (ψ φ : Fin w.n → ℂ) (t : ℝ) :
    w.evap (pureState (ψ + (t : ℂ) • φ)) =
      w.evap (pureState ψ)
        + (t : ℂ) • w.evap (vecMulVec ψ (star φ) + vecMulVec φ (star ψ))
        + ((t : ℂ) ^ 2) • w.evap (pureState φ) := by
  rw [pureState_line]
  first
    | (simp only [map_add, map_smul]; done)
    | (simp only [LinearMap.map_add, LinearMap.map_smul]; done)
    | simp

def quarticPoly {n : ℕ} (a b c : Matrix (Fin n) (Fin n) ℂ) (α β γ : ℂ) : Polynomial ℂ :=
  Polynomial.C ((a * a).trace)
    + Polynomial.C ((a * b).trace + (b * a).trace) * Polynomial.X
    + Polynomial.C ((a * c).trace + (b * b).trace + (c * a).trace) * Polynomial.X ^ 2
    + Polynomial.C ((b * c).trace + (c * b).trace) * Polynomial.X ^ 3
    + Polynomial.C ((c * c).trace) * Polynomial.X ^ 4
    - (Polynomial.C α + Polynomial.C β * Polynomial.X + Polynomial.C γ * Polynomial.X ^ 2) ^ 2

theorem defect_poly (w : World) (ψ φ : Fin w.n → ℂ) :
    ∃ p : Polynomial ℂ, ∀ t : ℝ, purityDefect w (ψ + (t : ℂ) • φ) = p.eval (t : ℂ) := by
  refine ⟨quarticPoly (w.evap (pureState ψ))
      (w.evap (vecMulVec ψ (star φ) + vecMulVec φ (star ψ))) (w.evap (pureState φ))
      (star ψ ⬝ᵥ ψ) (star ψ ⬝ᵥ φ + star φ ⬝ᵥ ψ) (star φ ⬝ᵥ φ), fun t => ?_⟩
  unfold purityDefect
  rw [evap_line, trace_sq_line, dot_line]
  simp only [quarticPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem finite_zeros (p : Polynomial ℂ) (hp : p.eval 0 ≠ 0) :
    {t : ℝ | p.eval (t : ℂ) = 0}.Finite := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hp Polynomial.eval_zero
  have hfin : {z : ℂ | p.IsRoot z}.Finite := by
    first
      | exact Polynomial.finite_setOf_isRoot hp0
      | exact (p.roots.toFinset.finite_toSet).subset (fun z hz => by
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
          exact hz)
  have hpre : (Complex.ofReal ⁻¹' {z : ℂ | p.IsRoot z}).Finite :=
    Set.Finite.preimage (by
      first
        | exact Complex.ofReal_injective.injOn
        | exact fun _ _ _ _ h => Complex.ofReal_injective h) hfin
  refine hpre.subset ?_
  intro t ht
  exact ht

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨ψ, hψ, hlt⟩ := h
  unfold Result
  refine ⟨ψ, hψ, fun φ => ?_⟩
  obtain ⟨p, hp⟩ := defect_poly w ψ φ
  have hd : purityDefect w ψ ≠ 0 := by
    intro h
    unfold purityDefect at h
    rw [hψ, one_pow, sub_eq_zero] at h
    unfold purity at hlt
    rw [h, Complex.one_re] at hlt
    exact lt_irrefl _ hlt
  have e := hp 0
  rw [Complex.ofReal_zero, zero_smul, add_zero] at e
  have h0 : p.eval 0 ≠ 0 := by
    rw [← e]
    exact hd
  have hset : {t : ℝ | purityDefect w (ψ + (t : ℂ) • φ) = 0} =
      {t : ℝ | p.eval (t : ℂ) = 0} := by
    ext t
    simp only [Set.mem_setOf_eq, hp t]
  rw [hset]
  exact finite_zeros p h0

theorem pureState_sq {n : ℕ} (v : Fin n → ℂ) :
    pureState v * pureState v = (star v ⬝ᵥ v) • pureState v := by
  ext i j
  simp only [pureState, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem trace_pureState {n : ℕ} (v : Fin n → ℂ) : (pureState v).trace = star v ⬝ᵥ v := by
  simp only [Matrix.trace, pureState, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem defect_id {n : ℕ} (v : Fin n → ℂ) :
    (pureState v * pureState v).trace - (star v ⬝ᵥ v) ^ 2 = 0 := by
  rw [pureState_sq, Matrix.trace_smul, trace_pureState, smul_eq_mul]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨ψ, _, hfin⟩ := h
  have hset : ∀ φ : Fin unitaryWorld.n → ℂ,
      {t : ℝ | purityDefect unitaryWorld (ψ + (t : ℂ) • φ) = 0} = Set.univ := by
    intro φ
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    unfold purityDefect
    exact defect_id _
  have h0 := hfin 0
  rw [hset 0] at h0
  exact Set.infinite_univ h0
