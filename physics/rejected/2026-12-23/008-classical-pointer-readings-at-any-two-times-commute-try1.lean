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
/-- Heisenberg-picture observable after `t` elementary ticks: `(U†)^t M U^t`. -/
def heis (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) (t : ℕ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star w.U ^ t * M * w.U ^ t

/-- Every pointer observable at every tick commutes with every pointer observable at every tick. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ s t : ℕ,
    heis w (w.A k) s * heis w (w.A l) t = heis w (w.A l) t * heis w (w.A k) s

-- @@ Proof
def colMat {n : ℕ} (b : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun k i => b i k)

lemma ustar (w : World) : star w.U * w.U = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp w.hU

lemma mul_colMat_apply {n : ℕ} (b : Fin n → Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (k i : Fin n) : (M * colMat b) k i = (M.mulVec (b i)) k := by
  simp [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma basis_left {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0) :
    Matrix.conjTranspose (colMat b) * colMat b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colMat, Matrix.of_apply,
    Matrix.one_apply]
  exact hb i j

lemma basis_inv {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0) :
    colMat b * Matrix.conjTranspose (colMat b) = 1 := by
  have h := basis_left b hb
  rw [← Matrix.inv_eq_left_inv h]
  exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse h)

lemma commute_of_eig {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i)
    (hN : ∀ i, ∃ μ : ℂ, N.mulVec (b i) = μ • b i) :
    M * N = N * M := by
  have hB := basis_inv b hb
  have key : M * N * colMat b = N * M * colMat b := by
    ext k i
    rw [mul_colMat_apply, mul_colMat_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    obtain ⟨μ, hμ⟩ := hM i
    obtain ⟨ν, hν⟩ := hN i
    rw [hν, hμ, Matrix.mulVec_smul, Matrix.mulVec_smul, hμ, hν, smul_smul, smul_smul,
      mul_comm]
  calc M * N = M * N * (colMat b * Matrix.conjTranspose (colMat b)) := by
        rw [hB, Matrix.mul_one]
    _ = N * M * (colMat b * Matrix.conjTranspose (colMat b)) := by
        simp only [← Matrix.mul_assoc, key]
    _ = N * M := by rw [hB, Matrix.mul_one]

lemma conj_eig (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (M : Matrix (Fin w.n) (Fin w.n) ℂ) (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i) :
    ∀ i, ∃ μ : ℂ, (star w.U * M * w.U).mulVec (b i) = μ • b i := by
  intro i
  obtain ⟨c, -, hc⟩ := hdet i
  obtain ⟨μ, hμ⟩ := hM (σ i)
  refine ⟨μ, ?_⟩
  have hUU : star w.U * w.U = 1 := ustar w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hμ,
    smul_comm c μ (b (σ i)), Matrix.mulVec_smul, ← hc, Matrix.mulVec_mulVec, hUU,
    Matrix.one_mulVec]

lemma heis_zero (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) : heis w M 0 = M := by
  simp only [heis, pow_zero, Matrix.one_mul, Matrix.mul_one]

lemma heis_succ (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) (t : ℕ) :
    heis w M (t + 1) = star w.U * heis w M t * w.U := by
  unfold heis
  rw [pow_succ' (star w.U) t, pow_succ w.U t]
  simp only [Matrix.mul_assoc]

lemma heis_eig (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (M : Matrix (Fin w.n) (Fin w.n) ℂ) (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i) :
    ∀ t i, ∃ μ : ℂ, (heis w M t).mulVec (b i) = μ • b i := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [heis_zero]
    exact hM i
  | succ t ih =>
    rw [heis_succ]
    exact conj_eig w b σ hdet _ ih

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h k l s t
  unfold Hypothesis at h
  obtain ⟨b, hb, σ, hdet, hobs, -⟩ := h
  exact commute_of_eig b hb _ _ (heis_eig w b σ hdet (w.A k) (hobs k) s)
    (heis_eig w b σ hdet (w.A l) (hobs l) t)

/-- Pauli-Z, a second pointer observable. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

def obsPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![sxObs, szObs]

lemma obsPair_herm : ∀ k, (obsPair k).IsHermitian := by
  intro k
  show (obsPair k).conjTranspose = obsPair k
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [obsPair, sxObs, szObs, Matrix.conjTranspose_apply]

lemma sx_sz_ne : sxObs * szObs ≠ szObs * sxObs := by
  intro h
  have h3 := congrFun (congrFun h 0) 1
  norm_num [sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h3

def twoObsWorld : World where
  n := 2
  U := 1
  hU := one_mem _
  ψ := fun _ => upState
  hψ := fun t => by simp
  hnorm := by simp [upState, Fin.sum_univ_two]
  m := 2
  A := obsPair
  hA := obsPair_herm

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoObsWorld, ?_⟩
  intro h
  have h1 := h (0 : Fin 2) (1 : Fin 2) 0 0
  simp only [heis_zero] at h1
  exact sx_sz_ne h1
