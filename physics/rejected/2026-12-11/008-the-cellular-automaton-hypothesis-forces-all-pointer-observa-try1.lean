-- @@ Hyp
/-!
't Hooft's cellular-automaton hypothesis (arXiv:1405.1548), finite-dimensional model.

A `World` is a quantum description of a closed system. It has:
* a finite-dimensional Hilbert space `ℂ^n`,
* a unitary `U` for one elementary (Planck-time) step of time evolution,
* the actual state of the universe `ψ t` at every tick `t`, normalised and evolving by `U`,
* a finite family of Hermitian "pointer" observables `A k`. These are the macroscopic,
  classically recorded quantities, such as measurement outcomes.

These are modelling assumptions only. Nothing in `World` says the system is classical.

The hypothesis says there is an ontological basis `b`, which is an orthonormal basis of
`ℂ^n` whose elements are the definite classical states of the automaton, such that:
1. Determinism: one time step sends each ontological state to exactly one ontological
   state, given by a permutation `σ`. A phase factor is allowed because it is unobservable.
2. Classical observables are definite: every pointer observable has a definite value on
   each ontological state. In other words, each `b i` is an eigenvector of each `A k`.
3. No real superpositions: at every time the actual state of the universe is, up to a
   phase, a single ontological state. A superposition of ontological states is only a
   statistical description and never the real state.
-/

structure World : Type where
  n : ℕ
  U : Matrix (Fin n) (Fin n) ℂ
  hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ
  ψ : ℕ → Fin n → ℂ
  hψ : ∀ t, ψ (t + 1) = U.mulVec (ψ t)
  hnorm : ∑ i, ‖ψ 0 i‖ ^ 2 = 1
  m : ℕ
  A : Fin m → Matrix (Fin n) (Fin n) ℂ
  hA : ∀ k, (A k).IsHermitian

def Hypothesis (w : World) : Prop :=
  ∃ b : Fin w.n → Fin w.n → ℂ,
    -- `b` is an orthonormal basis (n orthonormal vectors in ℂ^n): the ontological states
    (∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0) ∧
    ∃ σ : Equiv.Perm (Fin w.n),
      -- deterministic automaton step: an ontological state goes to an ontological state
      (∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i)) ∧
      -- classical (pointer) quantities have definite values on ontological states
      (∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i) ∧
      -- the real state is never a superposition of ontological states
      (∀ t, ∃ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • b i)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ n := 1
            U := 1
            hU := one_mem _
            ψ := fun _ _ => 1
            hψ := fun t => by simp
            hnorm := by simp
            m := 0
            A := fun k => k.elim0
            hA := fun k => k.elim0 }, ?_⟩
  unfold Hypothesis
  dsimp only
  refine ⟨fun _ _ => 1, ?_, 1, ?_, ?_, ?_⟩
  · intro i j
    rw [Subsingleton.elim i j]
    simp
  · intro i
    exact ⟨1, by simp, by simp⟩
  · intro k
    exact k.elim0
  · intro t
    exact ⟨(0 : Fin 1), 1, by simp, by simp⟩

/-- Pauli-X, used as a pointer observable. -/
def sxObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]

/-- A state that is a superposition of the eigenstates of `sxObs`. -/
def upState : Fin 2 → ℂ := ![1, 0]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ n := 2
            U := 1
            hU := one_mem _
            ψ := fun _ => upState
            hψ := fun t => by simp
            hnorm := by simp [upState, Fin.sum_univ_two]
            m := 1
            A := fun _ => sxObs
            hA := fun _ => by
              show sxObs.conjTranspose = sxObs
              ext i j
              fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply] }, ?_⟩
  intro h
  unfold Hypothesis at h
  dsimp only at h
  obtain ⟨b, -, σ, -, hobs, hreal⟩ := h
  obtain ⟨i, c, hc, h0⟩ := hreal 0
  obtain ⟨μ, hμ⟩ := hobs (0 : Fin 1) i
  have h0' : upState = c • b i := h0
  have hμ' : sxObs.mulVec (b i) = μ • b i := hμ
  have h1 : sxObs.mulVec upState = μ • upState := by
    rw [h0', Matrix.mulVec_smul, hμ', smul_comm]
  have h2 := congrFun h1 1
  simp [sxObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2

-- @@ Stmt
/-- All pointer (macroscopically recorded) observables are mutually compatible. -/
def Result (w : World) : Prop :=
  ∀ k l, w.A k * w.A l = w.A l * w.A k

-- @@ Proof
/-- The matrix whose `i`-th column is the vector `b i`. -/
def basisMat {n : ℕ} (b : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r i => b i r

lemma basisMat_orth {n : ℕ} (b : Fin n → Fin n → ℂ)
    (horth : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0) :
    (basisMat b).conjTranspose * basisMat b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, basisMat, Matrix.of_apply]
  exact horth i j

lemma basisMat_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → Fin n → ℂ)
    (μ : Fin n → ℂ) (h : ∀ i, A.mulVec (b i) = μ i • b i) :
    A * basisMat b = basisMat b * Matrix.diagonal μ := by
  ext r i
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hi := congrFun (h i) r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  simp only [basisMat, Matrix.of_apply]
  rw [hi, mul_comm]

lemma right_inv_of_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hBB : B.conjTranspose * B = 1) : B * B.conjTranspose = 1 := by
  first
    | exact mul_eq_one_comm.mp hBB
    | exact Matrix.mul_eq_one_comm.1 hBB
    | (rw [← Matrix.inv_eq_left_inv hBB]
       exact Matrix.mul_nonsing_inv B (Matrix.isUnit_det_of_left_inverse hBB))
    | (have hu : IsUnit B.det := Matrix.isUnit_det_of_left_inverse hBB
       have h1 : B⁻¹ = B.conjTranspose := Matrix.inv_eq_left_inv hBB
       rw [← h1]
       exact Matrix.mul_nonsing_inv B hu)

lemma comm_of_simul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hBB : B.conjTranspose * B = 1)
    (P Q : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n → ℂ)
    (hP : P * B = B * Matrix.diagonal p) (hQ : Q * B = B * Matrix.diagonal q) :
    P * Q = Q * P := by
  have hBB' : B * B.conjTranspose = 1 := right_inv_of_left B hBB
  have rep : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
      M * B = B * Matrix.diagonal d → M = B * Matrix.diagonal d * B.conjTranspose := by
    intro M d h
    calc M = M * (B * B.conjTranspose) := by rw [hBB', mul_one]
      _ = M * B * B.conjTranspose := by rw [mul_assoc]
      _ = B * Matrix.diagonal d * B.conjTranspose := by rw [h]
  have prod : ∀ d e : Fin n → ℂ,
      (B * Matrix.diagonal d * B.conjTranspose) * (B * Matrix.diagonal e * B.conjTranspose)
        = B * Matrix.diagonal (fun i => d i * e i) * B.conjTranspose := by
    intro d e
    calc (B * Matrix.diagonal d * B.conjTranspose) * (B * Matrix.diagonal e * B.conjTranspose)
        = B * Matrix.diagonal d * (B.conjTranspose * B) * Matrix.diagonal e
            * B.conjTranspose := by simp only [mul_assoc]
      _ = B * Matrix.diagonal (fun i => d i * e i) * B.conjTranspose := by
            rw [hBB, mul_one, mul_assoc B, Matrix.diagonal_mul_diagonal]
  rw [rep P p hP, rep Q q hQ, prod, prod]
  rw [show (fun i => p i * q i) = (fun i => q i * p i) from funext fun i => mul_comm _ _]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h k l
  obtain ⟨b, horth, σ, -, hobs, -⟩ := h
  choose μ hμ using hobs
  exact comm_of_simul (basisMat b) (basisMat_orth b horth) (w.A k) (w.A l) (μ k) (μ l)
    (basisMat_eig (w.A k) b (μ k) (hμ k)) (basisMat_eig (w.A l) b (μ l) (hμ l))

/-- Pauli-Z, used as a second pointer observable. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := 1
            hU := one_mem _
            ψ := fun _ => upState
            hψ := fun t => by simp
            hnorm := by simp [upState, Fin.sum_univ_two]
            m := 2
            A := ![sxObs, szObs]
            hA := fun k => by
              fin_cases k
              · show sxObs.conjTranspose = sxObs
                ext i j
                fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply]
              · show szObs.conjTranspose = szObs
                ext i j
                fin_cases i <;> fin_cases j <;> simp [szObs, Matrix.conjTranspose_apply] }, ?_⟩
  intro h
  have h1 : (sxObs * szObs) 0 1 = (szObs * sxObs) 0 1 :=
    congrFun (congrFun (h (0 : Fin 2) (1 : Fin 2)) (0 : Fin 2)) (1 : Fin 2)
  norm_num [sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h1
