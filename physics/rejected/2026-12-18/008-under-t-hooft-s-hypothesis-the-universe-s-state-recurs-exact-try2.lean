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
/-- Exact recurrence: after `n!` ticks the actual state of the universe returns to itself
up to a global unit phase, at every time `t`. -/
def Result (w : World) : Prop :=
  ∀ t : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ (t + Nat.factorial w.n) = c • w.ψ t

-- @@ Proof
theorem psi_shift (w : World) (t s : ℕ) : w.ψ (t + s) = (w.U ^ s).mulVec (w.ψ t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, w.hψ, ih, pow_succ' w.U s, ← Matrix.mulVec_mulVec]

theorem orbit (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (s : ℕ) (i : Fin w.n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (w.U ^ s).mulVec (b i) = c • b ((σ ^ s) i) := by
  induction s with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨d, hd, h'⟩ := hstep ((σ ^ s) i)
    refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
    rw [pow_succ' w.U s, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h', smul_smul,
      pow_succ' σ s, Equiv.Perm.mul_apply]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Result
  intro t
  unfold Hypothesis at h
  obtain ⟨b, -, σ, hstep, -, hreal⟩ := h
  obtain ⟨i, c, hc, hψt⟩ := hreal t
  obtain ⟨d, hd, hU⟩ := orbit w b σ hstep (Nat.factorial w.n) i
  have hσ : σ ^ Nat.factorial w.n = 1 := by
    have := pow_card_eq_one (x := σ)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  refine ⟨d, hd, ?_⟩
  rw [psi_shift, hψt, Matrix.mulVec_smul, hU, hσ, Equiv.Perm.one_apply, smul_comm]

def recU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]

def recPsi0 : Fin 2 → ℂ := ![3 / 5, 4 / 5]

theorem rec_unitary : recU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold recU
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.conj_I]

theorem rec_n3 : ‖(3 / 5 : ℂ)‖ = 3 / 5 := by
  have e : (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

theorem rec_n4 : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by
  have e : (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

theorem rec_norm : ∑ i, ‖recPsi0 i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  show ‖(3 / 5 : ℂ)‖ ^ 2 + ‖(4 / 5 : ℂ)‖ ^ 2 = 1
  rw [rec_n3, rec_n4]
  norm_num

def recWorld : World :=
  { n := 2
    U := recU
    hU := rec_unitary
    ψ := fun t => (recU ^ t).mulVec recPsi0
    hψ := fun t => by
      show (recU ^ (t + 1)).mulVec recPsi0 = recU.mulVec ((recU ^ t).mulVec recPsi0)
      rw [pow_succ' recU t, ← Matrix.mulVec_mulVec]
    hnorm := by
      show ∑ i, ‖((recU ^ 0).mulVec recPsi0) i‖ ^ 2 = 1
      rw [pow_zero, Matrix.one_mulVec]
      exact rec_norm
    m := 0
    A := fun k => k.elim0
    hA := fun k => k.elim0 }

theorem rec_sq : recU ^ 2 = Matrix.diagonal ![1, -1] := by
  unfold recU
  rw [Matrix.diagonal_pow]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.I_sq]

theorem rec_a0 : (recU ^ (0 + Nat.factorial 2)).mulVec recPsi0 0 = 3 / 5 := by
  rw [zero_add, Nat.factorial_two, rec_sq, Matrix.mulVec_diagonal]
  simp [recPsi0]

theorem rec_a1 : (recU ^ (0 + Nat.factorial 2)).mulVec recPsi0 1 = -(4 / 5) := by
  rw [zero_add, Nat.factorial_two, rec_sq, Matrix.mulVec_diagonal]
  simp [recPsi0]

theorem rec_b0 : (recU ^ 0).mulVec recPsi0 0 = 3 / 5 := by
  simp [recPsi0]

theorem rec_b1 : (recU ^ 0).mulVec recPsi0 1 = 4 / 5 := by
  simp [recPsi0]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨recWorld, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨c, -, h⟩ := h 0
  have h' : (recU ^ (0 + Nat.factorial 2)).mulVec recPsi0
      = c • (recU ^ 0).mulVec recPsi0 := h
  have h0 : ((recU ^ (0 + Nat.factorial 2)).mulVec recPsi0) (0 : Fin 2)
      = (c • (recU ^ 0).mulVec recPsi0) (0 : Fin 2) := congrFun h' 0
  have h1 : ((recU ^ (0 + Nat.factorial 2)).mulVec recPsi0) (1 : Fin 2)
      = (c • (recU ^ 0).mulVec recPsi0) (1 : Fin 2) := congrFun h' 1
  rw [rec_a0, Pi.smul_apply, rec_b0, smul_eq_mul] at h0
  rw [rec_a1, Pi.smul_apply, rec_b1, smul_eq_mul] at h1
  have : (8 / 5 : ℂ) = 0 := by linear_combination (4 / 3 : ℂ) * h0 - h1
  norm_num at this
