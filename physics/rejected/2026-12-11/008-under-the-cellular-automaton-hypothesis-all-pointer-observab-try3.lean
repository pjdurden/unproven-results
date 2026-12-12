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
/-- Heisenberg-picture observable after `s` Planck steps: `(U^s)† X U^s`. -/
def heis (w : World) (s : ℕ) (X : Matrix (Fin w.n) (Fin w.n) ℂ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ s) * X * w.U ^ s

/-- All pointer observables, evolved to arbitrary times, commute with each other. -/
def Result (w : World) : Prop :=
  ∀ (s s' : ℕ) (k l : Fin w.m),
    heis w s (w.A k) * heis w s' (w.A l) = heis w s' (w.A l) * heis w s (w.A k)

-- @@ Proof
def basisMat {n : ℕ} (b : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r i => b i r

lemma basisMat_star_mul {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0) :
    star (basisMat b) * basisMat b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, basisMat, Matrix.of_apply]
  exact hb i j

lemma right_inv_of_left_inv {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ)
    (h : C * B = 1) : B * C = 1 := by
  first
    | exact mul_eq_one_comm.mp h
    | exact Matrix.mul_eq_one_comm.mp h
    | (have h2 := Matrix.mul_nonsing_inv B (Matrix.isUnit_det_of_left_inverse h)
       rwa [Matrix.inv_eq_left_inv h] at h2)

lemma unitary_pow_star_mul (w : World) (s : ℕ) : star (w.U ^ s) * w.U ^ s = 1 := by
  have h : w.U ^ s ∈ Matrix.unitaryGroup (Fin w.n) ℂ := pow_mem w.hU s
  exact (Matrix.mem_unitaryGroup_iff').mp h

lemma pow_mulVec_basis (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i)) :
    ∀ s i, ∃ c : ℂ, ∃ j, (w.U ^ s).mulVec (b i) = c • b j := by
  intro s
  induction s with
  | zero => intro i; exact ⟨1, i, by simp⟩
  | succ s ih =>
    intro i
    obtain ⟨c, -, hc⟩ := hdet i
    obtain ⟨c', j, hj⟩ := ih (σ i)
    refine ⟨c * c', j, ?_⟩
    rw [pow_succ, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hj, smul_smul]

lemma heis_eig (w : World) (b : Fin w.n → Fin w.n → ℂ) (s : ℕ) (i : Fin w.n)
    (X : Matrix (Fin w.n) (Fin w.n) ℂ)
    (horb : ∃ c : ℂ, ∃ j, (w.U ^ s).mulVec (b i) = c • b j)
    (heig : ∀ j, ∃ μ : ℂ, X.mulVec (b j) = μ • b j) :
    ∃ μ : ℂ, (heis w s X).mulVec (b i) = μ • b i := by
  obtain ⟨c, j, hj⟩ := horb
  obtain ⟨μ, hμ⟩ := heig j
  refine ⟨μ, ?_⟩
  have h1 : X.mulVec ((w.U ^ s).mulVec (b i)) = μ • (w.U ^ s).mulVec (b i) := by
    rw [hj, Matrix.mulVec_smul, hμ, smul_comm]
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, unitary_pow_star_mul, Matrix.one_mulVec]

lemma eq_diag {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hBB : basisMat b * star (basisMat b) = 1)
    (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hM : ∀ i, M.mulVec (b i) = μ i • b i) :
    M = basisMat b * Matrix.diagonal μ * star (basisMat b) := by
  have hMB : M * basisMat b = basisMat b * Matrix.diagonal μ := by
    ext r i
    rw [Matrix.mul_diagonal]
    have := congrFun (hM i) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply]
    simp only [basisMat, Matrix.of_apply]
    rw [this]
    ring
  calc M = M * (basisMat b * star (basisMat b)) := by rw [hBB, Matrix.mul_one]
    _ = basisMat b * Matrix.diagonal μ * star (basisMat b) := by
      rw [← Matrix.mul_assoc, hMB]

lemma conj_diag_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hb : star B * B = 1)
    (d e : Fin n → ℂ) :
    (B * Matrix.diagonal d * star B) * (B * Matrix.diagonal e * star B)
      = B * (Matrix.diagonal d * Matrix.diagonal e) * star B := by
  have h1 : ∀ X : Matrix (Fin n) (Fin n) ℂ, star B * (B * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, hb, Matrix.one_mul]
  simp only [Matrix.mul_assoc, h1]

lemma conj_diag_comm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hb : star B * B = 1)
    (μ ν : Fin n → ℂ) :
    (B * Matrix.diagonal μ * star B) * (B * Matrix.diagonal ν * star B) =
    (B * Matrix.diagonal ν * star B) * (B * Matrix.diagonal μ * star B) := by
  have hdc : Matrix.diagonal μ * Matrix.diagonal ν = Matrix.diagonal ν * Matrix.diagonal μ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  rw [conj_diag_mul B hb μ ν, conj_diag_mul B hb ν μ, hdc]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, hon, σ, hdet, hobs, -⟩ := h
  have hSB := basisMat_star_mul b hon
  have hBS : basisMat b * star (basisMat b) = 1 :=
    right_inv_of_left_inv (basisMat b) (star (basisMat b)) hSB
  have horb := pow_mulVec_basis w b σ hdet
  have hdiag : ∀ s k, ∃ μ : Fin w.n → ℂ,
      heis w s (w.A k) = basisMat b * Matrix.diagonal μ * star (basisMat b) := by
    intro s k
    have hex : ∀ i, ∃ μ : ℂ, (heis w s (w.A k)).mulVec (b i) = μ • b i :=
      fun i => heis_eig w b s i (w.A k) (horb s i) (hobs k)
    choose μ hμ using hex
    exact ⟨μ, eq_diag b hBS _ μ hμ⟩
  intro s s' k l
  obtain ⟨μ, hμ⟩ := hdiag s k
  obtain ⟨ν, hν⟩ := hdiag s' l
  rw [hμ, hν]
  exact conj_diag_comm (basisMat b) hSB μ ν

/-- Pauli-Z. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

def pauliPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![sxObs, szObs]

lemma pauliPair_herm (k : Fin 2) : (pauliPair k).IsHermitian := by
  fin_cases k <;>
  (unfold Matrix.IsHermitian
   ext i j
   fin_cases i <;> fin_cases j <;>
     simp [pauliPair, sxObs, szObs, Matrix.conjTranspose_apply])

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := 1
            hU := one_mem _
            ψ := fun _ => upState
            hψ := fun t => by simp
            hnorm := by simp [upState, Fin.sum_univ_two]
            m := 2
            A := pauliPair
            hA := pauliPair_herm }, ?_⟩
  intro h
  unfold Result at h
  dsimp only at h
  have h0 := h 0 0 (0 : Fin 2) (1 : Fin 2)
  have h1 := congrFun (congrFun h0 (0 : Fin 2)) (1 : Fin 2)
  norm_num [heis, pauliPair, sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h1
