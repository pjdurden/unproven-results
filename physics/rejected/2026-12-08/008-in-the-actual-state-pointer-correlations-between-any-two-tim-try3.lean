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
/-- Heisenberg-picture pointer observable `k` after `t` Planck ticks: `(U†)^t A_k U^t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  w.U.conjTranspose ^ t * w.A k * w.U ^ t

/-- Expectation value of an operator in the actual (initial) state of the universe. -/
def expect (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) : ℂ :=
  dotProduct (star (w.ψ 0)) (M.mulVec (w.ψ 0))

/-- All two-time correlations of pointer observables factorize into products of means. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ s t : ℕ,
    expect w (heis w k s * heis w l t) = expect w (heis w k s) * expect w (heis w l t)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, -, σ, hstep, hobs, hreal⟩ := h
  have hUU : w.U.conjTranspose * w.U = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff'.mp w.hU
    exact h1
  -- conjugation by one time step preserves diagonality on the ontological basis
  have key : ∀ M : Matrix (Fin w.n) (Fin w.n) ℂ,
      (∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i) →
      ∀ i, ∃ μ : ℂ, (w.U.conjTranspose * M * w.U).mulVec (b i) = μ • b i := by
    intro M hM i
    obtain ⟨c, -, hc⟩ := hstep i
    obtain ⟨μ, hμ⟩ := hM (σ i)
    refine ⟨μ, ?_⟩
    have e1 : M.mulVec (w.U.mulVec (b i)) = μ • w.U.mulVec (b i) := by
      rw [hc, Matrix.mulVec_smul, hμ, smul_comm]
    calc (w.U.conjTranspose * M * w.U).mulVec (b i)
        = w.U.conjTranspose.mulVec (M.mulVec (w.U.mulVec (b i))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • (w.U.conjTranspose * w.U).mulVec (b i) := by
          rw [e1, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = μ • b i := by rw [hUU, Matrix.one_mulVec]
  -- every Heisenberg-picture pointer observable is diagonal on the ontological basis
  have hdiag : ∀ k t i, ∃ μ : ℂ, (heis w k t).mulVec (b i) = μ • b i := by
    intro k t
    induction t with
    | zero =>
      intro i
      obtain ⟨μ, hμ⟩ := hobs k i
      refine ⟨μ, ?_⟩
      have e : heis w k 0 = w.A k := by
        simp only [heis, pow_zero, one_mul, mul_one]
      rw [e]
      exact hμ
    | succ t ih =>
      intro i
      obtain ⟨μ, hμ⟩ := key _ ih i
      refine ⟨μ, ?_⟩
      have e : heis w k (t + 1) = w.U.conjTranspose * heis w k t * w.U := by
        simp only [heis]
        rw [pow_succ' w.U.conjTranspose t, pow_succ w.U t]
        simp only [mul_assoc]
      rw [e]
      exact hμ
  -- normalisation of the actual state
  have hterm : ∀ i, star (w.ψ 0) i * w.ψ 0 i = ((‖w.ψ 0 i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have e : star (w.ψ 0) i = (starRingEnd ℂ) (w.ψ 0 i) := rfl
    first
      | (rw [e, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq])
      | (rw [e, mul_comm, Complex.mul_conj, ← Complex.sq_norm])
      | (rw [e, Complex.conj_mul']; push_cast; ring)
  have hN : dotProduct (star (w.ψ 0)) (w.ψ 0) = 1 := by
    have hs : dotProduct (star (w.ψ 0)) (w.ψ 0) = ((∑ i, ‖w.ψ 0 i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun i _ => hterm i)
    rw [hs, w.hnorm, Complex.ofReal_one]
  intro k l s t
  obtain ⟨j, c, -, h0⟩ := hreal 0
  obtain ⟨μ, hμ⟩ := hdiag k s j
  obtain ⟨ν, hν⟩ := hdiag l t j
  have hX : (heis w k s).mulVec (w.ψ 0) = μ • w.ψ 0 := by
    rw [h0, Matrix.mulVec_smul, hμ, smul_comm]
  have hY : (heis w l t).mulVec (w.ψ 0) = ν • w.ψ 0 := by
    rw [h0, Matrix.mulVec_smul, hν, smul_comm]
  have hXY : (heis w k s * heis w l t).mulVec (w.ψ 0) = (μ * ν) • w.ψ 0 := by
    rw [← Matrix.mulVec_mulVec, hY, Matrix.mulVec_smul, hX, smul_smul, mul_comm ν μ]
  simp only [expect]
  rw [hXY, hX, hY]
  first
    | simp only [dotProduct_smul, hN, smul_eq_mul, mul_one]
    | simp only [Matrix.dotProduct_smul, hN, smul_eq_mul, mul_one]
    | simp [hN]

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
  have h1 := h 0 0 0 0
  simp [expect, heis, sxObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply] at h1
