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

/-- There is a normalised infalling state `χ` such that, for every vector `φ`, all real
superpositions `φ + t χ` evaporate to mixed states, with at most two exceptional values of `t`.
The scalar `c` ranges over all ways of normalising the superposition. -/
def Result (w : World) : Prop :=
  ∃ χ : Fin w.n → ℂ, star χ ⬝ᵥ χ = 1 ∧
    ∀ φ : Fin w.n → ℂ, ∃ a b : ℝ, ∀ t : ℝ, t ≠ a → t ≠ b →
      φ + (t : ℂ) • χ ≠ 0 ∧
      ∀ c : ℂ, star (c • (φ + (t : ℂ) • χ)) ⬝ᵥ (c • (φ + (t : ℂ) • χ)) = 1 →
        purity (w.evap (pureState (c • (φ + (t : ℂ) • χ)))) < 1

-- @@ Proof
open Matrix
open scoped ComplexOrder

/-! ### Real quartics -/

theorem no_three_sorted (c0 c1 c2 c3 c4 x y z : ℝ) (h4 : 0 < c4)
    (hq : ∀ t : ℝ, 0 ≤ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4)
    (hx : c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 = 0)
    (hy : c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 = 0)
    (hz : c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 = 0)
    (hxy : x < y) (hyz : y < z) : False := by
  have hxz : x < z := lt_trans hxy hyz
  have d1 : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxy)
  have d2 : z - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxz)
  have d3 : z - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hyz)
  have hS : c1 + c2 * (x + y) + c3 * (x ^ 2 + x * y + y ^ 2)
      + c4 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) = 0 := by
    have h : (y - x) * (c1 + c2 * (x + y) + c3 * (x ^ 2 + x * y + y ^ 2)
        + c4 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3)) = 0 := by
      linear_combination hy - hx
    exact (mul_eq_zero.mp h).resolve_left d1
  have hS' : c1 + c2 * (x + z) + c3 * (x ^ 2 + x * z + z ^ 2)
      + c4 * (x ^ 3 + x ^ 2 * z + x * z ^ 2 + z ^ 3) = 0 := by
    have h : (z - x) * (c1 + c2 * (x + z) + c3 * (x ^ 2 + x * z + z ^ 2)
        + c4 * (x ^ 3 + x ^ 2 * z + x * z ^ 2 + z ^ 3)) = 0 := by
      linear_combination hz - hx
    exact (mul_eq_zero.mp h).resolve_left d2
  have hT : c2 + c3 * (x + y + z)
      + c4 * (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) = 0 := by
    have h : (z - y) * (c2 + c3 * (x + y + z)
        + c4 * (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x)) = 0 := by
      linear_combination hS' - hS
    exact (mul_eq_zero.mp h).resolve_left d3
  have hfac : ∀ t : ℝ, c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4
      = (t - x) * (t - y) * (t - z) * (c3 + c4 * (t + x + y + z)) := by
    intro t
    linear_combination hx + (t - x) * hS + (t - x) * (t - y) * hT
  have h1 := hq ((x + y) / 2)
  rw [hfac ((x + y) / 2)] at h1
  have h2 := hq ((y + z) / 2)
  rw [hfac ((y + z) / 2)] at h2
  have P1 : 0 < ((x + y) / 2 - x) * ((x + y) / 2 - y) * ((x + y) / 2 - z) :=
    mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
  have P2 : ((y + z) / 2 - x) * ((y + z) / 2 - y) * ((y + z) / 2 - z) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  have l1 : 0 ≤ c3 + c4 * ((x + y) / 2 + x + y + z) := by
    by_contra hc
    have h := mul_neg_of_pos_of_neg P1 (not_le.mp hc)
    linarith
  have l2 : c3 + c4 * ((y + z) / 2 + x + y + z) ≤ 0 := by
    by_contra hc
    have h := mul_neg_of_neg_of_pos P2 (not_le.mp hc)
    linarith
  have h5 : 0 < c4 * (z - x) := mul_pos h4 (by linarith)
  nlinarith [h5, l1, l2]

theorem two_exceptions (c0 c1 c2 c3 c4 : ℝ) (h4 : 0 < c4)
    (hq : ∀ t : ℝ, 0 ≤ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4) :
    ∃ a b : ℝ, ∀ t : ℝ, t ≠ a → t ≠ b →
      0 < c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 := by
  by_contra hcon
  have hcon' : ∀ a b : ℝ, ∃ t : ℝ, t ≠ a ∧ t ≠ b ∧
      c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 ≤ 0 := by
    intro a b
    by_contra h
    refine hcon ⟨a, b, fun t ha hb => ?_⟩
    by_contra hp
    exact h ⟨t, ha, hb, not_lt.mp hp⟩
  obtain ⟨x, _, _, hx⟩ := hcon' 0 0
  obtain ⟨y, hyx, _, hy⟩ := hcon' x x
  obtain ⟨z, hzx, hzy, hz⟩ := hcon' x y
  have hx' := le_antisymm hx (hq x)
  have hy' := le_antisymm hy (hq y)
  have hz' := le_antisymm hz (hq z)
  rcases lt_or_gt_of_ne hyx with h1 | h1 <;>
  rcases lt_or_gt_of_ne hzx with h2 | h2 <;>
  rcases lt_or_gt_of_ne hzy with h3 | h3 <;>
  first
    | exact no_three_sorted c0 c1 c2 c3 c4 x y z h4 hq hx' hy' hz' (by assumption) (by assumption)
    | exact no_three_sorted c0 c1 c2 c3 c4 x z y h4 hq hx' hz' hy' (by assumption) (by assumption)
    | exact no_three_sorted c0 c1 c2 c3 c4 y x z h4 hq hy' hx' hz' (by assumption) (by assumption)
    | exact no_three_sorted c0 c1 c2 c3 c4 y z x h4 hq hy' hz' hx' (by assumption) (by assumption)
    | exact no_three_sorted c0 c1 c2 c3 c4 z x y h4 hq hz' hx' hy' (by assumption) (by assumption)
    | exact no_three_sorted c0 c1 c2 c3 c4 z y x h4 hq hz' hy' hx' (by assumption) (by assumption)
    | linarith

/-! ### The purity defect -/

/-- `(Tr M)² - Tr(M²)`, which is `1 - purity` for a matrix of trace one. -/
def traceDefect {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (M.trace * M.trace - (M * M).trace).re

theorem minor_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : M.PosSemidef)
    (i j : Fin n) : 0 ≤ M i i * M j j - M i j * M j i := by
  have h1 := (h.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h1
  first
    | exact h1
    | simpa using h1

theorem defect_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : M.PosSemidef) :
    0 ≤ traceDefect M := by
  have e : M.trace * M.trace - (M * M).trace
      = ∑ i, ∑ j, (M i i * M j j - M i j * M j i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul_sum,
      Finset.sum_sub_distrib]
  have e2 : traceDefect M = ∑ i, ∑ j, (M i i * M j j - M i j * M j i).re := by
    unfold traceDefect
    rw [e]
    simp only [Complex.re_sum]
  rw [e2]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact (Complex.le_def.mp (minor_nonneg M h i j)).1

theorem re_poly (k0 k1 k2 k3 k4 : ℂ) (t : ℝ) :
    (k0 + k1 * (t : ℂ) + k2 * (t : ℂ) ^ 2 + k3 * (t : ℂ) ^ 3 + k4 * (t : ℂ) ^ 4).re
      = k0.re + k1.re * t + k2.re * t ^ 2 + k3.re * t ^ 3 + k4.re * t ^ 4 := by
  have h : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := by
    intro z r
    simp [Complex.mul_re]
  simp only [← Complex.ofReal_pow, Complex.add_re, h]

theorem defect_expand {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    traceDefect (X + (t : ℂ) • Y + ((t : ℂ) ^ 2) • Z)
      = (X.trace * X.trace - (X * X).trace).re
        + (2 * X.trace * Y.trace - (X * Y).trace - (Y * X).trace).re * t
        + (Y.trace * Y.trace + 2 * X.trace * Z.trace - (Y * Y).trace
            - (X * Z).trace - (Z * X).trace).re * t ^ 2
        + (2 * Y.trace * Z.trace - (Y * Z).trace - (Z * Y).trace).re * t ^ 3
        + traceDefect Z * t ^ 4 := by
  unfold traceDefect
  refine Eq.trans ?_ (re_poly _ _ _ _ _ t)
  refine congrArg Complex.re ?_
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

theorem defect_smul {n : ℕ} (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    traceDefect ((r : ℂ) • M) = r ^ 2 * traceDefect M := by
  unfold traceDefect
  have h : ((r : ℂ) • M).trace * ((r : ℂ) • M).trace - (((r : ℂ) • M) * ((r : ℂ) • M)).trace
      = ((r ^ 2 : ℝ) : ℂ) * (M.trace * M.trace - (M * M).trace) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul]

/-! ### Pure states -/

def colMat {n : ℕ} (a : Fin n → ℂ) : Matrix (Fin n) (Fin 1) ℂ := fun i _ => a i

theorem pure_pos {n : ℕ} (a : Fin n → ℂ) : (pureState a).PosSemidef := by
  have h : pureState a = colMat a * (colMat a)ᴴ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    rfl
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose (colMat a)

theorem trace_pure {n : ℕ} (a : Fin n → ℂ) : (pureState a).trace = star a ⬝ᵥ a := by
  show ∑ i, a i * star (a i) = ∑ i, star (a i) * a i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pure_line {n : ℕ} (φ χ : Fin n → ℂ) (t : ℝ) :
    pureState (φ + (t : ℂ) • χ)
      = pureState φ + (t : ℂ) • (vecMulVec φ (star χ) + vecMulVec χ (star φ))
        + ((t : ℂ) ^ 2) • pureState χ := by
  ext i j
  show (φ i + (t : ℂ) * χ i) * star (φ j + (t : ℂ) * χ j)
    = φ i * star (φ j) + (t : ℂ) * (φ i * star (χ j) + χ i * star (φ j))
      + (t : ℂ) ^ 2 * (χ i * star (χ j))
  have ht : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  rw [star_add, star_mul', ht]
  ring

theorem pure_smul {n : ℕ} (c : ℂ) (v : Fin n → ℂ) :
    pureState (c • v) = ((Complex.normSq c : ℝ) : ℂ) • pureState v := by
  ext i j
  show (c * v i) * star (c * v j) = ((Complex.normSq c : ℝ) : ℂ) * (v i * star (v j))
  rw [← Complex.mul_conj, star_mul']
  show c * v i * (star c * star (v j)) = c * star c * (v i * star (v j))
  ring

theorem lin_line {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (X Y Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    E (X + (t : ℂ) • Y + ((t : ℂ) ^ 2) • Z)
      = E X + (t : ℂ) • E Y + ((t : ℂ) ^ 2) • E Z := by
  rw [map_add, map_add, map_smul, map_smul]

/-! ### Defect of the final radiation -/

theorem defect_normalised (w : World) (u : Fin w.n → ℂ) (hu : star u ⬝ᵥ u = 1) :
    traceDefect (w.evap (pureState u)) = 1 - purity (w.evap (pureState u)) := by
  have ht : (w.evap (pureState u)).trace = 1 := by
    rw [w.trace_pres (pureState u), trace_pure, hu]
  unfold traceDefect purity
  rw [ht, Complex.sub_re, one_mul, Complex.one_re]

theorem ne_zero_of_defect (w : World) (v : Fin w.n → ℂ)
    (hD : 0 < traceDefect (w.evap (pureState v))) : v ≠ 0 := by
  intro hv
  have h : pureState v = 0 := by
    rw [hv]
    ext i j
    show (0 : ℂ) * star (0 : ℂ) = 0
    rw [zero_mul]
  rw [h, map_zero] at hD
  simp [traceDefect] at hD

theorem mixed_of_defect (w : World) (v : Fin w.n → ℂ) (c : ℂ)
    (hD : 0 < traceDefect (w.evap (pureState v)))
    (hu : star (c • v) ⬝ᵥ (c • v) = 1) :
    purity (w.evap (pureState (c • v))) < 1 := by
  have h1 := defect_normalised w (c • v) hu
  have hr : Complex.normSq c ≠ 0 := by
    intro h
    have hc : c = 0 := Complex.normSq_eq_zero.mp h
    rw [hc] at hu
    simp at hu
  have h2 : traceDefect (w.evap (pureState (c • v)))
      = Complex.normSq c ^ 2 * traceDefect (w.evap (pureState v)) := by
    rw [pure_smul c v, map_smul, defect_smul]
  have h3 : 0 < Complex.normSq c ^ 2 * traceDefect (w.evap (pureState v)) :=
    mul_pos (pow_pos (lt_of_le_of_ne (Complex.normSq_nonneg c) (Ne.symm hr)) 2) hD
  linarith

/-! ### Main theorems -/

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨χ, hχ, hlt⟩ := hw
  refine ⟨χ, hχ, fun φ => ?_⟩
  have h4 : 0 < traceDefect (w.evap (pureState χ)) := by
    rw [defect_normalised w χ hχ]
    linarith
  have hline : ∀ t : ℝ, w.evap (pureState (φ + (t : ℂ) • χ))
      = w.evap (pureState φ)
        + (t : ℂ) • w.evap (vecMulVec φ (star χ) + vecMulVec χ (star φ))
        + ((t : ℂ) ^ 2) • w.evap (pureState χ) := by
    intro t
    rw [pure_line φ χ t]
    exact lin_line w.evap _ _ _ t
  have hexp := fun t : ℝ =>
    (congrArg traceDefect (hline t)).trans (defect_expand _ _ _ t)
  have hnn : ∀ t : ℝ, 0 ≤ traceDefect (w.evap (pureState (φ + (t : ℂ) • χ))) :=
    fun t => defect_nonneg _ (w.pos_pres _ (pure_pos _))
  have hq := fun t : ℝ => (hnn t).trans_eq (hexp t)
  obtain ⟨a, b, hab⟩ := two_exceptions _ _ _ _ _ h4 hq
  refine ⟨a, b, fun t ha hb => ?_⟩
  have hD : 0 < traceDefect (w.evap (pureState (φ + (t : ℂ) • χ))) :=
    (hab t ha hb).trans_eq (hexp t).symm
  exact ⟨ne_zero_of_defect w _ hD, fun c hc => mixed_of_defect w _ c hD hc⟩

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hw
  obtain ⟨χ, hχ, h⟩ := hw
  obtain ⟨a, b, hab⟩ := h 0
  obtain ⟨t, ha, hb, ht0⟩ : ∃ t : ℝ, t ≠ a ∧ t ≠ b ∧ t ≠ 0 := by
    refine ⟨|a| + |b| + 1, ?_, ?_, ?_⟩
    · intro h
      linarith [le_abs_self a, abs_nonneg b]
    · intro h
      linarith [le_abs_self b, abs_nonneg a]
    · intro h
      linarith [abs_nonneg a, abs_nonneg b]
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  obtain ⟨_, hm⟩ := hab t ha hb
  have hc : ((t : ℂ)⁻¹) • ((0 : Fin w.n → ℂ) + (t : ℂ) • χ) = χ := by
    rw [zero_add, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hfin := hm ((t : ℂ)⁻¹) (by rw [hc]; exact hχ)
  rw [hc] at hfin
  exact ⟨χ, hχ, hfin⟩

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun h => hw (reverse w h)⟩
