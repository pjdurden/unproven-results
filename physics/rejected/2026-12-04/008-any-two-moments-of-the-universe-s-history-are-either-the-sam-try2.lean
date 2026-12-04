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
/-- Quantum overlap amplitude between the actual states of the universe at ticks `s` and `t`. -/
def overlap (w : World) (s t : ℕ) : ℂ := ∑ k, star (w.ψ s k) * w.ψ t k

/-- Any two moments of history are either the same state (overlap of modulus 1)
or perfectly distinguishable (overlap 0): intermediate overlaps never occur. -/
def Result (w : World) : Prop :=
  ∀ s t : ℕ, ‖overlap w s t‖ = 0 ∨ ‖overlap w s t‖ = 1

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h s t
  obtain ⟨b, hb, σ, -, -, hreal⟩ := h
  obtain ⟨i, c, hc, hs⟩ := hreal s
  obtain ⟨j, d, hd, ht⟩ := hreal t
  have key : overlap w s t = star c * d * (if i = j then 1 else 0) := by
    rw [← hb i j, Finset.mul_sum]
    unfold overlap
    rw [hs, ht]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    ring
  rw [key]
  split_ifs
  · right
    rw [mul_one, norm_mul, norm_star, hc, hd, mul_one]
  · left
    rw [mul_zero, norm_zero]

def ca : ℝ := 3 / 5
def sa : ℝ := 4 / 5

def rot : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(ca : ℂ), -(sa : ℂ)], ![(sa : ℂ), (ca : ℂ)]]

def rotWorld : World :=
  { n := 2
    U := rot
    hU := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> norm_num [ca, sa]
    ψ := fun t => (rot ^ t).mulVec upState
    hψ := fun t => by simp only [pow_succ', Matrix.mulVec_mulVec]
    hnorm := by simp [upState, Fin.sum_univ_two]
    m := 0
    A := fun k => k.elim0
    hA := fun k => k.elim0 }

lemma rotWorld_ψ0 : rotWorld.ψ 0 = upState := by
  show (rot ^ 0).mulVec upState = upState
  rw [pow_zero, Matrix.one_mulVec]

lemma rotWorld_ψ1 : rotWorld.ψ 1 = ![(ca : ℂ), (sa : ℂ)] := by
  show (rot ^ 1).mulVec upState = _
  rw [pow_one]
  ext k
  fin_cases k <;> simp [rot, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨rotWorld, ?_⟩
  intro h
  have h01 := h 0 1
  have hov : overlap rotWorld 0 1 = (ca : ℂ) := by
    unfold overlap
    rw [rotWorld_ψ0, rotWorld_ψ1]
    show ∑ k : Fin 2, star (upState k) * ![(ca : ℂ), (sa : ℂ)] k = (ca : ℂ)
    simp [upState, Fin.sum_univ_two]
  rw [hov, Complex.norm_real, Real.norm_eq_abs] at h01
  norm_num [ca] at h01
