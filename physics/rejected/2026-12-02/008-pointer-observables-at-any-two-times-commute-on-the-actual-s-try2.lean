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
/-- Heisenberg-picture pointer observable: `A k` read out `s` ticks later. -/
def heis (w : World) (k : Fin w.m) (s : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  (w.U ^ s).conjTranspose * w.A k * w.U ^ s

/-- Every two-time commutator of pointer observables annihilates the actual state. -/
def Result (w : World) : Prop :=
  ∀ t s s' : ℕ, ∀ k l : Fin w.m,
    (heis w k s * heis w l s' - heis w l s' * heis w k s).mulVec (w.ψ t) = 0

-- @@ Proof
lemma psi_add (w : World) (t s : ℕ) : w.ψ (t + s) = (w.U ^ s).mulVec (w.ψ t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, w.hψ, ih, pow_succ', Matrix.mulVec_mulVec]

lemma unit_pow (w : World) (s : ℕ) : (w.U ^ s).conjTranspose * w.U ^ s = 1 := by
  have h : w.U ^ s ∈ Matrix.unitaryGroup (Fin w.n) ℂ := pow_mem w.hU s
  first
  | exact Matrix.mem_unitaryGroup_iff'.mp h
  | simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h
  | exact unitary.star_mul_self_of_mem h
  | exact Unitary.star_mul_self_of_mem h

lemma heis_eigen (w : World) (hyp : Hypothesis w) (t s : ℕ) (k : Fin w.m) :
    ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t := by
  obtain ⟨b, -, σ, -, hobs, hreal⟩ := hyp
  obtain ⟨i, c, -, hc⟩ := hreal (t + s)
  obtain ⟨μ, hμ⟩ := hobs k i
  refine ⟨μ, ?_⟩
  have hA : (w.A k).mulVec (w.ψ (t + s)) = μ • w.ψ (t + s) := by
    rw [hc, Matrix.mulVec_smul, hμ, smul_comm]
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← psi_add, hA,
    Matrix.mulVec_smul, psi_add, Matrix.mulVec_mulVec, unit_pow, Matrix.one_mulVec]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp t s s' k l
  obtain ⟨μ, hμ⟩ := heis_eigen w hyp t s k
  obtain ⟨ν, hν⟩ := heis_eigen w hyp t s' l
  have h1 : (heis w k s * heis w l s').mulVec (w.ψ t) = (μ * ν) • w.ψ t := by
    rw [← Matrix.mulVec_mulVec, hν, Matrix.mulVec_smul, hμ, smul_smul, mul_comm]
  have h2 : (heis w l s' * heis w k s).mulVec (w.ψ t) = (μ * ν) • w.ψ t := by
    rw [← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul, hν, smul_smul]
  rw [Matrix.sub_mulVec, h1, h2, sub_self]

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
              · first | exact sx_herm | simpa using sx_herm
              · first | exact sz_herm | simpa using sz_herm }, ?_⟩
  intro h
  have h0 := h 0 0 0 (0 : Fin 2) (1 : Fin 2)
  have h1 := congrFun h0 (1 : Fin 2)
  simp [heis, sxObs, szObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.sub_apply] at h1 <;> norm_num at h1
