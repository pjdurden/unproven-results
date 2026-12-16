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

/-- Two states can be told apart with zero error by a single yes/no measurement.
The measurement has operators `M` (yes) and `N` (no) with `M†M + N†N = 1`, and the
probability of yes on a state `τ` is `Tr(M τ M†)`. Zero error means that "no" never
occurs on `ρ` and "yes" never occurs on `σ`. -/
def Distinguishable {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (m : ℕ) (M N : Matrix (Fin m) (Fin n) ℂ),
    Mᴴ * M + Nᴴ * N = 1 ∧ (N * ρ * Nᴴ).trace = 0 ∧ (M * σ * Mᴴ).trace = 0

/-- Some two orthogonal pure states are perfectly distinguishable before collapse, but
no measurement on the final radiation distinguishes them perfectly. -/
def Result (w : World) : Prop :=
  ∃ ψ φ : Fin w.n → ℂ,
    star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧ star ψ ⬝ᵥ φ = 0 ∧
    Distinguishable (pureState ψ) (pureState φ) ∧
    ¬ Distinguishable (w.evap (pureState ψ)) (w.evap (pureState φ))

-- @@ Proof
open Matrix
open scoped ComplexOrder

/-! ### Pure states -/

theorem ps_trace {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    (pureState ψ).trace = 1 := by
  have e : (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
    show ∑ i, ψ i * star (ψ i) = ∑ i, star (ψ i) * ψ i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact e.trans h

theorem ps_herm {n : ℕ} (ψ : Fin n → ℂ) : (pureState ψ)ᴴ = pureState ψ := by
  ext i j
  show star (ψ j * star (ψ i)) = ψ i * star (ψ j)
  rw [star_mul, star_star]

theorem ps_mul {n : ℕ} (ψ φ : Fin n → ℂ) (i j : Fin n) :
    (pureState ψ * pureState φ) i j = (star ψ ⬝ᵥ φ) * (ψ i * star (φ j)) := by
  rw [Matrix.mul_apply]
  show ∑ k, (ψ i * star (ψ k)) * (φ k * star (φ j))
    = (∑ k, star (ψ k) * φ k) * (ψ i * star (φ j))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem ps_idem {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  ext i j
  have e := ps_mul ψ ψ i j
  rw [h, one_mul] at e
  exact e

theorem ps_orth {n : ℕ} (ψ φ : Fin n → ℂ) (h : star ψ ⬝ᵥ φ = 0) :
    pureState ψ * pureState φ = 0 := by
  ext i j
  have e := ps_mul ψ φ i j
  rw [h, zero_mul] at e
  exact e

theorem ps_pos {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    (pureState ψ).PosSemidef := by
  have e := Matrix.posSemidef_conjTranspose_mul_self (pureState ψ)
  rw [ps_herm ψ, ps_idem ψ h] at e
  exact e

theorem dist_pure {n : ℕ} (ψ φ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1)
    (ho : star ψ ⬝ᵥ φ = 0) : Distinguishable (pureState ψ) (pureState φ) := by
  have h0 : (1 - pureState ψ) * pureState ψ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ps_idem ψ h, sub_self]
  have hN : (1 - pureState ψ)ᴴ * (1 - pureState ψ) = 1 - pureState ψ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, ps_herm ψ,
      Matrix.mul_sub, Matrix.mul_one, h0, sub_zero]
  refine ⟨n, pureState ψ, 1 - pureState ψ, ?_, ?_, ?_⟩
  · rw [hN, ps_herm ψ, ps_idem ψ h]
    abel
  · rw [h0, Matrix.zero_mul, Matrix.trace_zero]
  · rw [ps_orth ψ φ ho, Matrix.zero_mul, Matrix.trace_zero]

/-! ### Zero probability forces a zero product -/

theorem re_ms (z : ℂ) : (z * star z).re = Complex.normSq z := by
  first
  | (rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re])
  | (simp [Complex.normSq_apply])

theorem tr_re {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) :
    (B * Bᴴ).trace.re = ∑ i, ∑ j, Complex.normSq (B i j) := by
  show (∑ i, (B * Bᴴ) i i).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact re_ms (B i j)

theorem zero_of_trace_re {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (h : (B * Bᴴ).trace.re ≤ 0) : B = 0 := by
  rw [tr_re] at h
  ext i j
  have h1 : ∑ j, Complex.normSq (B i j) ≤ 0 :=
    le_trans (Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (B i j))
      (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i)) h
  have h2 : Complex.normSq (B i j) ≤ 0 :=
    le_trans (Finset.single_le_sum (f := fun j => Complex.normSq (B i j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j)) h1
  exact Complex.normSq_eq_zero.mp (le_antisymm h2 (Complex.normSq_nonneg _))

theorem form_nonneg {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (X : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ (X * A * Xᴴ).trace.re := by
  have h := (Complex.le_def.mp (hA.mul_mul_conjTranspose_same X).trace_nonneg).1
  rw [Complex.zero_re] at h
  exact h

theorem expand {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = A)
    (M : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    ((M - (t : ℂ) • (M * A)) * A * (M - (t : ℂ) • (M * A))ᴴ).trace.re
      = (M * A * Mᴴ).trace.re - t * ((M * A) * (M * A)ᴴ).trace.re
        - t * ((M * A) * (M * A)ᴴ).trace.re
        + t * t * ((M * A) * A * (M * A)ᴴ).trace.re := by
  have hs : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  have key : (M - (t : ℂ) • (M * A)) * A * (M - (t : ℂ) • (M * A))ᴴ
      = M * A * Mᴴ - (t : ℂ) • ((M * A) * (M * A)ᴴ)
        - (t : ℂ) • ((M * A) * (M * A)ᴴ)
        + ((t * t : ℝ) : ℂ) • ((M * A) * A * (M * A)ᴴ) := by
    rw [Complex.ofReal_mul]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hs, hA, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
    first
    | abel
    | module
  rw [key]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]

theorem real_aux (p q : ℝ) (hq : 0 ≤ q)
    (h : ∀ t : ℝ, 0 ≤ 0 - t * p - t * p + t * t * q) : p ≤ 0 := by
  by_contra hlt
  have hp : 0 < p := not_le.mp hlt
  have hq1 : 0 < q + 1 := by linarith
  have ht : 0 < p / (q + 1) := div_pos hp hq1
  have hne : q + 1 ≠ 0 := ne_of_gt hq1
  have he : p / (q + 1) * (q + 1) = p := by
    first
    | exact div_mul_cancel₀ p hne
    | field_simp
  have h1 := h (p / (q + 1))
  generalize p / (q + 1) = t at ht he h1
  have h2 : t * q = p - t := by linarith
  have h3 : t * t * q = t * p - t * t := by
    calc t * t * q = t * (t * q) := by ring
      _ = t * (p - t) := by rw [h2]
      _ = t * p - t * t := by ring
  have h4 : 0 < t * p := mul_pos ht hp
  have h5 : 0 < t * t := mul_pos ht ht
  linarith

theorem mul_eq_zero_of_trace {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (M : Matrix (Fin m) (Fin n) ℂ)
    (h : (M * A * Mᴴ).trace = 0) : M * A = 0 := by
  have hH : Aᴴ = A := hA.isHermitian.eq
  apply zero_of_trace_re
  refine real_aux _ _ (form_nonneg hA (M * A)) ?_
  intro t
  have h1 := form_nonneg hA (M - (t : ℂ) • (M * A))
  rw [expand A hH M t, h, Complex.zero_re] at h1
  exact h1

theorem orth_of_dist {n : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : Distinguishable ρ σ) :
    ρ * σ = 0 := by
  obtain ⟨m, M, N, hMN, hN, hM⟩ := h
  have h1 : M * σ = 0 := mul_eq_zero_of_trace hσ M hM
  have h2 : N * ρ = 0 := mul_eq_zero_of_trace hρ N hN
  have h3 : ρ * Nᴴ = 0 := by
    have e := congrArg Matrix.conjTranspose h2
    rw [Matrix.conjTranspose_mul, hρ.isHermitian.eq, Matrix.conjTranspose_zero] at e
    exact e
  calc ρ * σ = ρ * (Mᴴ * M + Nᴴ * N) * σ := by rw [hMN, Matrix.mul_one]
    _ = ρ * Mᴴ * (M * σ) + ρ * Nᴴ * (N * σ) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, h3, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-! ### Dimension counting: `n` mutually orthogonal states in dimension `n` are pure -/

theorem purity_of_orth {n : ℕ} (σ : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hp : ∀ j, (σ j)ᴴ = σ j) (ht : ∀ j, (σ j).trace = 1)
    (ho : ∀ i j, i ≠ j → σ i * σ j = 0) (i0 : Fin n) :
    (σ i0 * σ i0).trace = 1 := by
  have hk0 : ∀ j, ∃ k, ∃ i, σ j i k ≠ 0 := by
    intro j
    by_contra h
    have h' : ∀ k i, σ j i k = 0 := fun k i =>
      by_contra fun hne => h ⟨k, i, hne⟩
    have h0 : (σ j).trace = 0 := by
      show ∑ i, σ j i i = 0
      exact Finset.sum_eq_zero fun i _ => h' i i
    rw [ht j] at h0
    exact one_ne_zero h0
  choose k iw hki using hk0
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin n) (Fin n) ℂ, ∀ i j, V i j = σ j i (k j) :=
    ⟨Matrix.of fun i j => σ j i (k j), fun _ _ => rfl⟩
  have hVV : ∀ i j, (Vᴴ * V) i j = (σ i * σ j) (k i) (k j) := by
    intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : star (σ i l (k i)) = σ i (k i) l := congrFun (congrFun (hp i) (k i)) l
    rw [Matrix.conjTranspose_apply, hV l i, hV l j, e]
  have hd : ∀ j, (Vᴴ * V) j j ≠ 0 := by
    intro j h0
    have e : ((Vᴴ * V) j j).re = ∑ l, Complex.normSq (V l j) := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm]
      exact re_ms _
    rw [h0, Complex.zero_re] at e
    have h1 : Complex.normSq (V (iw j) j) ≤ ∑ l, Complex.normSq (V l j) :=
      Finset.single_le_sum (f := fun l => Complex.normSq (V l j))
        (fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ _)
    have h2 : Complex.normSq (V (iw j) j) = 0 :=
      le_antisymm (h1.trans (le_of_eq e.symm)) (Complex.normSq_nonneg _)
    have h3 := Complex.normSq_eq_zero.mp h2
    rw [hV] at h3
    exact hki j h3
  obtain ⟨W, hWV⟩ : ∃ W : Matrix (Fin n) (Fin n) ℂ, W * V = 1 := by
    refine ⟨Matrix.diagonal (fun j => ((Vᴴ * V) j j)⁻¹) * Vᴴ, ?_⟩
    ext i j
    rw [Matrix.mul_assoc, Matrix.diagonal_mul]
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (hd i)
    · have z : (Vᴴ * V) i j = 0 := by
        rw [hVV i j, ho i j h, Matrix.zero_apply]
      rw [Matrix.one_apply_ne h, z, mul_zero]
  have hVW : V * W = 1 := by
    first
    | exact Matrix.mul_eq_one_comm.mp hWV
    | exact _root_.mul_eq_one_comm.mp hWV
  have hS : ∀ i j, σ i0 i j = (σ i0 * V) i i0 * W i0 j := by
    intro i j
    have e : σ i0 = σ i0 * V * W := by
      rw [Matrix.mul_assoc, hVW, Matrix.mul_one]
    have e1 : σ i0 i j = (σ i0 * V * W) i j := congrFun (congrFun e i) j
    rw [e1, Matrix.mul_apply]
    refine Finset.sum_eq_single i0 ?_ ?_
    · intro m _ hm
      have z1 : (σ i0 * V) i m = (σ i0 * σ m) i (k m) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ => by rw [hV]
      have z : (σ i0 * V) i m = 0 := by
        rw [z1, ho i0 m (Ne.symm hm), Matrix.zero_apply]
      rw [z, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n → ℂ, ∀ i j, σ i0 i j = a i * b j :=
    ⟨fun i => (σ i0 * V) i i0, fun j => W i0 j, hS⟩
  have t1 : ∑ i, a i * b i = 1 := by
    have h' : (σ i0).trace = ∑ i, a i * b i := by
      show ∑ i, σ i0 i i = _
      exact Finset.sum_congr rfl fun i _ => hab i i
    exact h'.symm.trans (ht i0)
  calc (σ i0 * σ i0).trace = ∑ i, ∑ j, (a i * b i) * (a j * b j) := by
        show ∑ i, (σ i0 * σ i0) i i = _
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hab i j, hab j i]
        ring
    _ = (∑ i, a i * b i) * (∑ j, a j * b j) := by rw [Finset.sum_mul_sum]
    _ = 1 := by rw [t1, one_mul]

/-! ### Extending a unit vector to an orthonormal basis -/

theorem inner_eq_sum {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ x y = ∑ l, star (x l) * y l := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  first
  | exact mul_comm _ _
  | rfl
  | simp [mul_comm]

theorem norm_one_of_inner {n : ℕ} (x : EuclideanSpace ℂ (Fin n))
    (h1 : inner ℂ x x = (1 : ℂ)) : ‖x‖ = 1 := by
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [h1] at h2
  have h3 : (1 : ℝ) = ‖x‖ ^ 2 := by
    rw [← h2]
    simp
  have h4 : (‖x‖ - 1) * (‖x‖ + 1) = 0 := by
    have e : (‖x‖ - 1) * (‖x‖ + 1) = ‖x‖ ^ 2 - 1 := by ring
    rw [e, ← h3, sub_self]
  have h5 := norm_nonneg x
  rcases mul_eq_zero.mp h4 with h | h
  · linarith
  · linarith

theorem extend {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    ∃ (i0 : Fin n) (f : Fin n → Fin n → ℂ), f i0 = ψ ∧
      (∀ i, star (f i) ⬝ᵥ f i = 1) ∧
      ∀ i j, i ≠ j → star (f i) ⬝ᵥ f j = 0 := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := by
    by_contra hne
    have h0 : star ψ ⬝ᵥ ψ = 0 :=
      Finset.sum_eq_zero fun i _ => absurd (Nonempty.intro i) hne
    rw [h0] at h
    exact zero_ne_one h
  have hx : inner ℂ (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin n))
      (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin n)) = (1 : ℂ) :=
    (inner_eq_sum _ _).trans h
  have hv : Orthonormal ℂ (({i0} : Set (Fin n)).restrict
      (fun _ : Fin n => (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin n)))) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · exact norm_one_of_inner _ hx
    · exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp i.2).trans
        (Set.mem_singleton_iff.mp j.2).symm)) hij
  have hc : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
    simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hc
  refine ⟨i0, fun i l => b i l, ?_, ?_, ?_⟩
  · funext l
    exact congrArg (fun x : EuclideanSpace ℂ (Fin n) => x l)
      (hb i0 (Set.mem_singleton i0))
  · intro i
    have e : inner ℂ (b i) (b i) = (1 : ℂ) :=
      (orthonormal_iff_ite.mp b.orthonormal i i).trans (if_pos rfl)
    exact (inner_eq_sum (b i) (b i)).symm.trans e
  · intro i j hij
    have e : inner ℂ (b i) (b j) = (0 : ℂ) := b.orthonormal.2 hij
    exact (inner_eq_sum (b i) (b j)).symm.trans e

/-! ### Main theorem -/

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨ψ, hψ, hlt⟩ := hw
  by_contra hR
  obtain ⟨i0, f, hf0, hf1, hf2⟩ := extend ψ hψ
  have hpos : ∀ i, (w.evap (pureState (f i))).PosSemidef := fun i =>
    w.pos_pres _ (ps_pos _ (hf1 i))
  have orth : ∀ i j, i ≠ j →
      w.evap (pureState (f i)) * w.evap (pureState (f j)) = 0 := by
    intro i j hij
    by_contra hne
    apply hR
    refine ⟨f i, f j, hf1 i, hf1 j, hf2 i j hij,
      dist_pure _ _ (hf1 i) (hf2 i j hij), ?_⟩
    intro hd
    exact hne (orth_of_dist (hpos i) (hpos j) hd)
  have hp := purity_of_orth (fun i => w.evap (pureState (f i)))
    (fun i => (hpos i).isHermitian.eq)
    (fun i => (w.trace_pres _).trans (ps_trace _ (hf1 i))) orth i0
  have hp' : (w.evap (pureState ψ) * w.evap (pureState ψ)).trace = 1 := by
    rw [← hf0]
    exact hp
  unfold purity at hlt
  rw [hp', Complex.one_re] at hlt
  exact lt_irrefl _ hlt

/-- A qubit world with trivial, hence unitary, evolution. -/
def qubitIdWorld : World where
  n := 2
  evap := LinearMap.id
  trace_pres := fun _ => rfl
  pos_pres := fun _ h => h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨qubitIdWorld, ?_⟩
  intro h
  obtain ⟨ψ, φ, _, _, _, h4, h5⟩ := h
  exact h5 h4
