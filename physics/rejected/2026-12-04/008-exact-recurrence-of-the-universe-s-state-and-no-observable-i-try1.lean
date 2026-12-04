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
def Result (w : World) : Prop :=
  (∃ p : ℕ, 0 < p ∧ ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ (t + p) = c • w.ψ t) ∧
  (∀ t k l, (w.A k * w.A l).mulVec (w.ψ t) = (w.A l * w.A k).mulVec (w.ψ t))

-- @@ Proof
lemma traj (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (i0 : Fin w.n) (c0 : ℂ) (hc0 : ‖c0‖ = 1) (h0 : w.ψ 0 = c0 • b i0) :
    ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • b ((σ ^ t) i0) := by
  intro t
  induction t with
  | zero =>
    refine ⟨c0, hc0, ?_⟩
    rw [pow_zero, Equiv.Perm.one_apply]
    exact h0
  | succ t ih =>
    obtain ⟨c, hc, ht⟩ := ih
    obtain ⟨d, hd, hU⟩ := hstep ((σ ^ t) i0)
    refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
    rw [w.hψ t, ht, Matrix.mulVec_smul, hU, smul_smul, pow_succ', Equiv.Perm.mul_apply]

lemma recur (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (i0 : Fin w.n)
    (htraj : ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • b ((σ ^ t) i0)) :
    ∃ p : ℕ, 0 < p ∧ ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ (t + p) = c • w.ψ t := by
  refine ⟨orderOf σ, orderOf_pos σ, fun t => ?_⟩
  obtain ⟨c1, hc1, h1⟩ := htraj (t + orderOf σ)
  obtain ⟨c2, hc2, h2⟩ := htraj t
  have hc2' : c2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc2
    exact zero_ne_one hc2
  refine ⟨c1 * c2⁻¹, by rw [norm_mul, norm_inv, hc1, hc2, inv_one, one_mul], ?_⟩
  rw [h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hc2', mul_one, pow_add,
    pow_orderOf_eq_one, mul_one]

lemma comm_on (w : World) (b : Fin w.n → Fin w.n → ℂ)
    (hobs : ∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i)
    (hreal : ∀ t, ∃ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • b i)
    (t : ℕ) (k l : Fin w.m) :
    (w.A k * w.A l).mulVec (w.ψ t) = (w.A l * w.A k).mulVec (w.ψ t) := by
  obtain ⟨i, c, -, h⟩ := hreal t
  obtain ⟨μ, hμ⟩ := hobs k i
  obtain ⟨ν, hν⟩ := hobs l i
  have key : ∀ (M N : Matrix (Fin w.n) (Fin w.n) ℂ) (α β : ℂ),
      M.mulVec (b i) = α • b i → N.mulVec (b i) = β • b i →
      (M * N).mulVec (c • b i) = (c * (α * β)) • b i := by
    intro M N α β hM hN
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hN, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hM, smul_smul, smul_smul]
    congr 1
    ring
  rw [h, key _ _ μ ν hμ hν, key _ _ ν μ hν hμ, mul_comm μ ν]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, -, σ, hstep, hobs, hreal⟩ := h
  obtain ⟨i0, c0, hc0, h0⟩ := hreal 0
  unfold Result
  exact ⟨recur w b σ i0 (traj w b σ hstep i0 c0 hc0 h0),
    fun t k l => comm_on w b hobs hreal t k l⟩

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
  unfold Result at h
  have h1 := h.2 0 (0 : Fin 2) (1 : Fin 2)
  have h2 := congrFun h1 (1 : Fin 2)
  simp [sxObs, szObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply] at h2 <;> norm_num at h2
