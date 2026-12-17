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
/-- Classical pointer quantities are mutually compatible: they all commute. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, w.A k * w.A l = w.A l * w.A k

-- @@ Proof
/-- The matrix whose `i`-th column is the vector `b i`. -/
def colMat {n : ℕ} (b : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r i => b i r

lemma colMat_mul_apply {n : ℕ} (b : Fin n → Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (r i : Fin n) :
    (M * colMat b) r i = (M.mulVec (b i)) r := by
  rfl

lemma right_inv_of_left_inv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (h1 : Matrix.conjTranspose B * B = 1) :
    B * Matrix.conjTranspose B = 1 := by
  first
  | exact mul_eq_one_comm.mp h1
  | exact Matrix.mul_eq_one_comm.mp h1
  | (have hu := Matrix.isUnit_det_of_left_inverse h1
     rw [← Matrix.inv_eq_left_inv h1]
     exact Matrix.mul_nonsing_inv _ hu)
  | (have hm : B ∈ Matrix.unitaryGroup (Fin n) ℂ :=
       Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose]; exact h1)
     have h3 := Matrix.mem_unitaryGroup_iff.mp hm
     rwa [Matrix.star_eq_conjTranspose] at h3)

lemma eq_of_cols {n : ℕ} (b : Fin n → Fin n → ℂ)
    (horth : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i, M.mulVec (b i) = N.mulVec (b i)) : M = N := by
  have h1 : Matrix.conjTranspose (colMat b) * colMat b = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [colMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact horth i j
  have h2 : colMat b * Matrix.conjTranspose (colMat b) = 1 :=
    right_inv_of_left_inv (colMat b) h1
  have h3 : M * colMat b = N * colMat b := by
    ext r i
    rw [colMat_mul_apply, colMat_mul_apply, h i]
  calc M = M * (colMat b * Matrix.conjTranspose (colMat b)) := by rw [h2, mul_one]
    _ = (M * colMat b) * Matrix.conjTranspose (colMat b) := by rw [mul_assoc]
    _ = (N * colMat b) * Matrix.conjTranspose (colMat b) := by rw [h3]
    _ = N := by rw [mul_assoc, h2, mul_one]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h k l
  obtain ⟨b, horth, σ, -, hobs, -⟩ := h
  apply eq_of_cols b horth
  intro i
  obtain ⟨μk, hk⟩ := hobs k i
  obtain ⟨μl, hl⟩ := hobs l i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hl, hk,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hk, hl, smul_smul, smul_smul, mul_comm]

/-- Pauli-Z. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

lemma sx_herm : sxObs.IsHermitian := by
  show sxObs.conjTranspose = sxObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply]

lemma sz_herm : szObs.IsHermitian := by
  show szObs.conjTranspose = szObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [szObs, Matrix.conjTranspose_apply]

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
              · exact sx_herm
              · exact sz_herm }, ?_⟩
  intro h
  have h01 := congrFun (congrFun (h (0 : Fin 2) (1 : Fin 2)) (0 : Fin 2)) (1 : Fin 2)
  norm_num [sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h01
