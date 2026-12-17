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
/-- A pointer observable in the Heisenberg picture, evolved forward by `s` elementary ticks. -/
def heis (w : World) (k : Fin w.m) (s : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  (Matrix.conjTranspose w.U) ^ s * w.A k * w.U ^ s

/-- The record history is jointly sharp: pointer observables at any two times commute, and
the actual state at any time is a simultaneous eigenstate of every pointer at every time. -/
def Result (w : World) : Prop :=
  (∀ (k l : Fin w.m) (s t : ℕ), heis w k s * heis w l t = heis w l t * heis w k s) ∧
  (∀ (k : Fin w.m) (s t : ℕ), ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t)

-- @@ Proof
/-- Matrix whose columns are the vectors `b i`. -/
def colMat {n : ℕ} (b : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k i => b i k

lemma conj_eig {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (b : Fin n → Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ U.mulVec (b i) = c • b (σ i))
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i) :
    ∀ i, ∃ μ : ℂ, (U.conjTranspose * M * U).mulVec (b i) = μ • b i := by
  intro i
  obtain ⟨c, -, hc⟩ := hstep i
  obtain ⟨μ, hμ⟩ := hM (σ i)
  have hUU : U.conjTranspose * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hback : c • (U.conjTranspose.mulVec (b (σ i))) = b i := by
    rw [← Matrix.mulVec_smul, ← hc, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  refine ⟨μ, ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hμ,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm c μ, hback]

lemma pow_eig {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (b : Fin n → Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ U.mulVec (b i) = c • b (σ i))
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i) :
    ∀ s : ℕ, ∀ i, ∃ μ : ℂ,
      (U.conjTranspose ^ s * M * U ^ s).mulVec (b i) = μ • b i := by
  intro s
  induction s with
  | zero =>
    intro i
    simpa only [pow_zero, one_mul, mul_one] using hM i
  | succ s ih =>
    have e : U.conjTranspose ^ (s + 1) * M * U ^ (s + 1)
        = U.conjTranspose * (U.conjTranspose ^ s * M * U ^ s) * U := by
      rw [pow_succ', pow_succ]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact conj_eig U _ hU b σ hstep ih

lemma ext_onb {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, M.mulVec (b i) = N.mulVec (b i)) :
    M = N := by
  have hBB : (colMat b).conjTranspose * colMat b = 1 := by
    ext i j
    simp only [colMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    exact hb i j
  have hBB' : colMat b * (colMat b).conjTranspose = 1 := by
    have hdet : IsUnit (colMat b).det := by
      have h1 := congrArg Matrix.det hBB
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact ⟨⟨(colMat b).det, (colMat b).conjTranspose.det,
        by rw [mul_comm]; exact h1, h1⟩, rfl⟩
    have hinv : (colMat b)⁻¹ = (colMat b).conjTranspose := Matrix.inv_eq_left_inv hBB
    rw [← hinv]
    exact Matrix.mul_nonsing_inv _ hdet
  have hMB : M * colMat b = N * colMat b := by
    ext k i
    have := congrFun (h i) k
    simpa [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  calc M = M * colMat b * (colMat b).conjTranspose := by
        rw [Matrix.mul_assoc, hBB', Matrix.mul_one]
    _ = N * colMat b * (colMat b).conjTranspose := by rw [hMB]
    _ = N := by rw [Matrix.mul_assoc, hBB', Matrix.mul_one]

lemma comm_of_eig {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i)
    (hN : ∀ i, ∃ μ : ℂ, N.mulVec (b i) = μ • b i) :
    M * N = N * M := by
  apply ext_onb b hb
  intro i
  obtain ⟨μ, hμ⟩ := hM i
  obtain ⟨ν, hν⟩ := hN i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, hμ, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hμ, hν, smul_comm]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, hb, σ, hstep, hobs, hreal⟩ := h
  have heig : ∀ (k : Fin w.m) (s : ℕ) (i : Fin w.n),
      ∃ μ : ℂ, (heis w k s).mulVec (b i) = μ • b i := by
    intro k s
    exact pow_eig w.U (w.A k) w.hU b σ hstep (hobs k) s
  refine ⟨fun k l s t => comm_of_eig b hb _ _ (heig k s) (heig l t), ?_⟩
  intro k s t
  obtain ⟨i, c, -, hψ⟩ := hreal t
  obtain ⟨μ, hμ⟩ := heig k s i
  refine ⟨μ, ?_⟩
  rw [hψ, Matrix.mulVec_smul, hμ, smul_comm]

theorem needs : ∃ w, ¬ Result w := by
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
  obtain ⟨-, h2⟩ := h
  obtain ⟨μ, hμ⟩ := h2 (0 : Fin 1) 0 0
  have h1 : sxObs.mulVec upState = μ • upState := by
    have h3 := hμ
    simp only [heis, pow_zero, one_mul, mul_one] at h3
    exact h3
  have h4 := congrFun h1 1
  simp [sxObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h4
