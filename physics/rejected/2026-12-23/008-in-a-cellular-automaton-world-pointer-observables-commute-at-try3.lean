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
/-- Pointer observable `k` in the Heisenberg picture at tick `t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * w.A k * w.U ^ t

/-- (1) pointer observables commute at all pairs of times;
(2) the actual state at every tick is a common eigenvector of every pointer
observable at every time (zero dispersion for every record in the history). -/
def Result (w : World) : Prop :=
  (∀ (k l : Fin w.m) (s t : ℕ), heis w k s * heis w l t = heis w l t * heis w k s) ∧
  (∀ (k : Fin w.m) (s t : ℕ), ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t)

-- @@ Proof
def colMat {n : ℕ} (b : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k i => b i k

def Eig {n : ℕ} (b : Fin n → Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i

lemma right_inv_of_left_inv {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (h : Q * P = 1) :
    P * Q = 1 := by
  first
  | exact (Matrix.inv_eq_left_inv h) ▸ Matrix.mul_nonsing_inv P (Matrix.isUnit_det_of_left_inverse h)
  | (rw [← Matrix.inv_eq_left_inv h]; exact Matrix.mul_nonsing_inv P (Matrix.isUnit_det_of_left_inverse h))
  | exact mul_eq_one_comm.mp h
  | exact Matrix.mul_eq_one_comm.mp h

lemma eq_of_basis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, M.mulVec (b i) = N.mulVec (b i)) :
    M = N := by
  have hP : (colMat b).conjTranspose * colMat b = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [colMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hb, Matrix.one_apply]
  have hP' : colMat b * (colMat b).conjTranspose = 1 :=
    right_inv_of_left_inv (colMat b) (colMat b).conjTranspose hP
  have hMP : M * colMat b = N * colMat b := by
    ext k i
    have := congrFun (h i) k
    simp only [Matrix.mul_apply, colMat, Matrix.of_apply]
    simpa [Matrix.mulVec, dotProduct] using this
  calc M = M * (colMat b * (colMat b).conjTranspose) := by rw [hP', Matrix.mul_one]
    _ = M * colMat b * (colMat b).conjTranspose := by rw [Matrix.mul_assoc]
    _ = N * colMat b * (colMat b).conjTranspose := by rw [hMP]
    _ = N := by rw [Matrix.mul_assoc, hP', Matrix.mul_one]

lemma comm_of_eig {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ) (hM : Eig b M) (hN : Eig b N) :
    M * N = N * M := by
  apply eq_of_basis b hb
  intro i
  obtain ⟨μ, hμ⟩ := hM i
  obtain ⟨ν, hν⟩ := hN i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, Matrix.mulVec_smul, hμ,
    Matrix.mulVec_smul, hν, smul_smul, smul_smul, mul_comm]

lemma conj_eig {n : ℕ} (b : Fin n → Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (σ : Equiv.Perm (Fin n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ U.mulVec (b i) = c • b (σ i))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : Eig b M) : Eig b (star U * M * U) := by
  intro i
  obtain ⟨c, hc, hUi⟩ := hstep i
  obtain ⟨μ, hμ⟩ := hM (σ i)
  have hsU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    exact zero_ne_one hc
  have h1 : (star U).mulVec (U.mulVec (b i)) = b i := by
    rw [Matrix.mulVec_mulVec, hsU, Matrix.one_mulVec]
  rw [hUi, Matrix.mulVec_smul] at h1
  have hinv : (star U).mulVec (b (σ i)) = c⁻¹ • b i := by
    rw [← h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have key : ∀ x : ℂ, c * x * c⁻¹ = x := fun x => by
    rw [mul_comm c x, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
  have key2 : ∀ x : ℂ, c * (x * c⁻¹) = x := fun x => by
    rw [← mul_assoc]; exact key x
  refine ⟨μ, ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUi, Matrix.mulVec_smul, hμ,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hinv]
  simp only [smul_smul, key2]

lemma heis_succ (w : World) (k : Fin w.m) (t : ℕ) :
    heis w k (t + 1) = star w.U * heis w k t * w.U := by
  unfold heis
  rw [pow_succ, star_mul]
  simp only [Matrix.mul_assoc]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, hb, σ, hstep, hobs, hreal⟩ := h
  have hE : ∀ k t, Eig b (heis w k t) := by
    intro k t
    induction t with
    | zero =>
      intro i
      obtain ⟨μ, hμ⟩ := hobs k i
      exact ⟨μ, by simpa [heis] using hμ⟩
    | succ t ih =>
      rw [heis_succ]
      exact conj_eig b w.U w.hU σ hstep _ ih
  refine ⟨fun k l s t => comm_of_eig b hb _ _ (hE k s) (hE l t), fun k s t => ?_⟩
  obtain ⟨i, c, -, hψ⟩ := hreal t
  obtain ⟨μ, hμ⟩ := hE k s i
  exact ⟨μ, by rw [hψ, Matrix.mulVec_smul, hμ, smul_comm]⟩

def sxM : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
def szM : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := 1
            hU := one_mem _
            ψ := fun _ => upState
            hψ := fun t => by simp
            hnorm := by simp [upState, Fin.sum_univ_two]
            m := 2
            A := ![sxM, szM]
            hA := fun k => by
              fin_cases k <;>
              · apply Matrix.IsHermitian.ext
                intro i j
                fin_cases i <;> fin_cases j <;> simp [sxM, szM] }, ?_⟩
  intro h
  have h2 := congrFun (congrFun (h.1 (0 : Fin 2) (1 : Fin 2) 0 0) 0) 1
  norm_num [heis, sxM, szM, Matrix.mul_apply, Fin.sum_univ_two] at h2
