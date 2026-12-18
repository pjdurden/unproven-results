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
/-- Pointer observables, Heisenberg-evolved by any number of ticks, commute with all
pointer observables: macroscopic records at different times are compatible. -/
def Result (w : World) : Prop :=
  ∀ (k l : Fin w.m) (s : ℕ),
    w.A k * (star (w.U ^ s) * w.A l * w.U ^ s) = (star (w.U ^ s) * w.A l * w.U ^ s) * w.A k

-- @@ Proof
lemma eq_of_mulVec_basis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, M.mulVec (b i) = N.mulVec (b i)) :
    M = N := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin n) (Fin n) ℂ, Q = Matrix.of fun k j => b j k :=
    ⟨_, rfl⟩
  have hQQ : star Q * Q = 1 := by
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    simp only [hQ, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact hb i j
  have hQQ' : Q * star Q = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hQQ)
  have hMQ : M * Q = N * Q := by
    ext r j
    simpa [Matrix.mul_apply, hQ, Matrix.mulVec, dotProduct] using congrFun (h j) r
  calc M = M * (Q * star Q) := by rw [hQQ', Matrix.mul_one]
    _ = (M * Q) * star Q := by rw [Matrix.mul_assoc]
    _ = (N * Q) * star Q := by rw [hMQ]
    _ = N := by rw [Matrix.mul_assoc, hQQ', Matrix.mul_one]

lemma comm_of_common_eig {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i)
    (hN : ∀ i, ∃ ν : ℂ, N.mulVec (b i) = ν • b i) : M * N = N * M := by
  apply eq_of_mulVec_basis b hb
  intro i
  obtain ⟨μ, hμ⟩ := hM i
  obtain ⟨ν, hν⟩ := hN i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, Matrix.mulVec_smul, hμ,
    Matrix.mulVec_smul, hν, smul_smul, smul_smul, mul_comm]

lemma evolve (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i)) :
    ∀ (s : ℕ) (i : Fin w.n), ∃ c : ℂ, ∃ j, (w.U ^ s).mulVec (b i) = c • b j := by
  intro s
  induction s with
  | zero => intro i; exact ⟨1, i, by simp⟩
  | succ s ih =>
    intro i
    obtain ⟨c, -, hc⟩ := hstep i
    obtain ⟨d, j, hd⟩ := ih (σ i)
    refine ⟨c * d, j, ?_⟩
    rw [pow_succ, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hd, smul_smul]

lemma heis_eig (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (hobs : ∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i)
    (l : Fin w.m) (s : ℕ) (i : Fin w.n) :
    ∃ μ : ℂ, (star (w.U ^ s) * w.A l * w.U ^ s).mulVec (b i) = μ • b i := by
  obtain ⟨c, j, hcj⟩ := evolve w b σ hstep s i
  obtain ⟨μ, hμ⟩ := hobs l j
  have hun : star (w.U ^ s) * w.U ^ s = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (pow_mem w.hU s)
  refine ⟨μ, ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcj, Matrix.mulVec_smul, hμ,
    smul_comm c μ (b j), Matrix.mulVec_smul, ← hcj, Matrix.mulVec_mulVec, hun,
    Matrix.one_mulVec]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, hb, σ, hstep, hobs, -⟩ := h
  intro k l s
  apply comm_of_common_eig b hb
  · exact hobs k
  · exact heis_eig w b σ hstep hobs l s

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

lemma herm_pair (k : Fin 2) : (if k = 0 then sxObs else szObs).IsHermitian := by
  split_ifs
  · exact sx_herm
  · exact sz_herm

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := 1
            hU := one_mem _
            ψ := fun _ => upState
            hψ := fun t => by simp
            hnorm := by simp [upState, Fin.sum_univ_two]
            m := 2
            A := fun k => if k = 0 then sxObs else szObs
            hA := herm_pair }, ?_⟩
  intro h
  have h1 := h (0 : Fin 2) (1 : Fin 2) 0
  have h2 := congrFun (congrFun h1 0) 1
  simp [sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h2
  norm_num at h2
