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
/-- Heisenberg-picture pointer observable `A_k` at tick `t`: `(U^t)† A_k U^t`. -/
def heis (w : World) (t : ℕ) (k : Fin w.m) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * w.A k * w.U ^ t

/-- All pointer observables, at all pairs of Planck times, commute; and the actual state
is at every time a simultaneous eigenvector of every pointer observable. -/
def Result (w : World) : Prop :=
  (∀ (s t : ℕ) (k l : Fin w.m), heis w s k * heis w t l = heis w t l * heis w s k) ∧
  (∀ (t : ℕ) (k : Fin w.m), ∃ μ : ℂ, (w.A k).mulVec (w.ψ t) = μ • w.ψ t)

-- @@ Proof
def basisMat {n : ℕ} (b : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun j i => b i j)

lemma col_mul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → Fin n → ℂ) :
    X * basisMat b = Matrix.of (fun j i => X.mulVec (b i) j) := by
  ext j i
  simp [basisMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma right_inv_of_left_inv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (h1 : star B * B = 1) : B * star B = 1 := by
  first
    | exact mul_eq_one_comm.mp h1
    | exact Matrix.mul_eq_one_comm.mp h1
    | (rw [← Matrix.inv_eq_left_inv h1]
       exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse h1))
    | (letI := Matrix.invertibleOfLeftInverse _ _ h1
       rw [← invOf_eq_left_inv h1]
       exact mul_invOf_self _)

lemma ext_basis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, X.mulVec (b i) = Y.mulVec (b i)) :
    X = Y := by
  have h1 : star (basisMat b) * basisMat b = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hb i j]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [basisMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  have h2 : basisMat b * star (basisMat b) = 1 := right_inv_of_left_inv _ h1
  have h3 : X * basisMat b = Y * basisMat b := by
    rw [col_mul, col_mul]
    ext j i
    simp only [Matrix.of_apply, h i]
  calc X = X * (basisMat b * star (basisMat b)) := by rw [h2, mul_one]
    _ = (X * basisMat b) * star (basisMat b) := by rw [mul_assoc]
    _ = (Y * basisMat b) * star (basisMat b) := by rw [h3]
    _ = Y := by rw [mul_assoc, h2, mul_one]

lemma comm_of_eig {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i)
    (hN : ∀ i, ∃ ν : ℂ, N.mulVec (b i) = ν • b i) :
    M * N = N * M := by
  apply ext_basis b hb
  intro i
  obtain ⟨μ, hμ⟩ := hM i
  obtain ⟨ν, hν⟩ := hN i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, Matrix.mulVec_smul, hμ,
    Matrix.mulVec_smul, hν, smul_comm]

lemma pow_step (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i)) :
    ∀ t i, ∃ c : ℂ, (w.U ^ t).mulVec (b i) = c • b ((σ ^ t) i) := by
  intro t
  induction t with
  | zero => intro i; exact ⟨1, by simp⟩
  | succ t ih =>
    intro i
    obtain ⟨c, hc⟩ := ih i
    obtain ⟨d, -, hd⟩ := hstep ((σ ^ t) i)
    refine ⟨d * c, ?_⟩
    rw [pow_succ' w.U t, pow_succ' σ t, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hd,
      Equiv.Perm.mul_apply, smul_smul, mul_comm]

lemma heis_eig (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (hobs : ∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i)
    (t : ℕ) (k : Fin w.m) (i : Fin w.n) :
    ∃ μ : ℂ, (heis w t k).mulVec (b i) = μ • b i := by
  obtain ⟨c, hc⟩ := pow_step w b σ hstep t i
  obtain ⟨μ, hμ⟩ := hobs k ((σ ^ t) i)
  refine ⟨μ, ?_⟩
  have hu : star (w.U ^ t) * w.U ^ t = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (pow_mem w.hU t)
  have key : (w.A k).mulVec ((w.U ^ t).mulVec (b i)) = μ • (w.U ^ t).mulVec (b i) := by
    rw [hc, Matrix.mulVec_smul, hμ, smul_comm]
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, key, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, hb, σ, hstep, hobs, hreal⟩ := h
  refine ⟨fun s t k l => comm_of_eig b hb _ _ (heis_eig w b σ hstep hobs s k)
    (heis_eig w b σ hstep hobs t l), ?_⟩
  intro t k
  obtain ⟨i, c, -, hψ⟩ := hreal t
  obtain ⟨μ, hμ⟩ := hobs k i
  exact ⟨μ, by rw [hψ, Matrix.mulVec_smul, hμ, smul_comm]⟩

/-- Pauli-Z, a second pointer observable. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

lemma sx_herm : sxObs.IsHermitian := by
  show sxObs.conjTranspose = sxObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply]

lemma sz_herm : szObs.IsHermitian := by
  show szObs.conjTranspose = szObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [szObs, Matrix.conjTranspose_apply]

lemma equal_time {w : World} (hR : Result w) (k l : Fin w.m) :
    w.A k * w.A l = w.A l * w.A k := by
  have h := hR.1 0 0 k l
  simpa [heis] using h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := 1
            hU := one_mem _
            ψ := fun _ => upState
            hψ := fun t => by simp
            hnorm := by simp [upState, Fin.sum_univ_two]
            m := 2
            A := fun k => if k = 0 then sxObs else szObs
            hA := fun k => by
              show (if k = 0 then sxObs else szObs).IsHermitian
              split_ifs
              exacts [sx_herm, sz_herm] }, ?_⟩
  intro hR
  have h := equal_time hR (0 : Fin 2) (1 : Fin 2)
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h2 <;> norm_num at h2
