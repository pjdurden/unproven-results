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
/-- Heisenberg-picture observable: `A` read out after `t` Planck ticks, `(U^t)† A U^t`. -/
def heis (w : World) (A : Matrix (Fin w.n) (Fin w.n) ℂ) (t : ℕ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * A * w.U ^ t

/-- Expectation value `⟨ψ₀| M |ψ₀⟩` in the actual state of the universe. -/
def expect (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) : ℂ :=
  dotProduct (star (w.ψ 0)) (M.mulVec (w.ψ 0))

/-- Two-time correlators of pointer observables factorize (in particular every pointer
reading is dispersion-free and no Leggett-Garg type temporal correlation survives). -/
def Result (w : World) : Prop :=
  ∀ (j k : Fin w.m) (s t : ℕ),
    expect w (heis w (w.A j) t * heis w (w.A k) s) =
      expect w (heis w (w.A j) t) * expect w (heis w (w.A k) s)

-- @@ Proof
lemma psi_eq (w : World) (t : ℕ) : w.ψ t = (w.U ^ t).mulVec (w.ψ 0) := by
  induction t with
  | zero => simp
  | succ t ih => rw [w.hψ t, ih, Matrix.mulVec_mulVec, pow_succ']

lemma unit_pow (w : World) (t : ℕ) : star (w.U ^ t) * w.U ^ t = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp (pow_mem w.hU t)

lemma eigen (w : World) (h : Hypothesis w) (k : Fin w.m) (t : ℕ) :
    ∃ μ : ℂ, (heis w (w.A k) t).mulVec (w.ψ 0) = μ • w.ψ 0 := by
  unfold Hypothesis at h
  obtain ⟨b, -, σ, -, hobs, hreal⟩ := h
  obtain ⟨i, c, -, hψt⟩ := hreal t
  obtain ⟨μ, hμ⟩ := hobs k i
  refine ⟨μ, ?_⟩
  have hA : (w.A k).mulVec (w.ψ t) = μ • w.ψ t := by
    rw [hψt, Matrix.mulVec_smul, hμ, smul_comm]
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← psi_eq w t, hA,
    Matrix.mulVec_smul, psi_eq w t, Matrix.mulVec_mulVec, unit_pow w t, Matrix.one_mulVec]

lemma psi0_dot (w : World) : dotProduct (star (w.ψ 0)) (w.ψ 0) = 1 := by
  have key : ∀ i, star (w.ψ 0) i * w.ψ 0 i = ((‖w.ψ 0 i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Pi.star_apply, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  unfold dotProduct
  simp_rw [key]
  rw [← Complex.ofReal_sum, w.hnorm, Complex.ofReal_one]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h j k s t
  obtain ⟨α, hα⟩ := eigen w h j t
  obtain ⟨β, hβ⟩ := eigen w h k s
  unfold expect
  rw [← Matrix.mulVec_mulVec, hβ, Matrix.mulVec_smul, hα]
  simp only [dotProduct_smul, smul_eq_mul, psi0_dot, mul_one]
  ring

lemma heis_zero (w : World) (A : Matrix (Fin w.n) (Fin w.n) ℂ) : heis w A 0 = A := by
  simp [heis]

lemma sx_sq : sxObs * sxObs = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.mul_apply, Fin.sum_univ_two]

lemma sx_up : sxObs.mulVec upState = ![0, 1] := by
  ext i
  fin_cases i <;> simp [sxObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def w2 : World :=
  { n := 2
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
      fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply] }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, ?_⟩
  intro h
  have h0 := h (0 : Fin 1) (0 : Fin 1) 0 0
  simp only [heis_zero] at h0
  change dotProduct (star upState) ((sxObs * sxObs).mulVec upState) =
      dotProduct (star upState) (sxObs.mulVec upState) *
        dotProduct (star upState) (sxObs.mulVec upState) at h0
  rw [sx_sq, Matrix.one_mulVec, sx_up] at h0
  simp [upState, dotProduct, Fin.sum_univ_two, Pi.star_apply] at h0
