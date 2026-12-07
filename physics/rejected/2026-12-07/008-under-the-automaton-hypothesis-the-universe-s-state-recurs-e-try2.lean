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
/-- Exact recurrence: the actual state returns to itself up to one global phase after
some period `p` with `1 ≤ p ≤ n`, at every tick. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ t, w.ψ (t + p) = d • w.ψ t

-- @@ Proof
lemma ont_iter (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i)) :
    ∀ k i, ∃ e : ℂ, ‖e‖ = 1 ∧ (w.U ^ k).mulVec (b i) = e • b ((σ ^ k) i) := by
  intro k
  induction k with
  | zero => intro i; exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    intro i
    obtain ⟨e, he, hk⟩ := ih i
    obtain ⟨c, hc, h1⟩ := hstep ((σ ^ k) i)
    refine ⟨c * e, by rw [norm_mul, hc, he, one_mul], ?_⟩
    rw [pow_succ' w.U k, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_smul, h1, smul_smul,
      mul_comm e c, pow_succ' σ k, Equiv.Perm.mul_apply]

lemma exists_return {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n ∧ (σ ^ p) i = i := by
  obtain ⟨a, c, hne, hac⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) => (σ ^ (k : ℕ)) i) (by simp)
  have key : ∀ a c : ℕ, a < c → (σ ^ a) i = (σ ^ c) i → (σ ^ (c - a)) i = i := by
    intro a c hlt h
    apply (σ ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact h.symm
  have hv : (a : ℕ) ≠ (c : ℕ) := fun h => hne (Fin.ext h)
  have ha := a.isLt
  have hc := c.isLt
  rcases lt_or_gt_of_ne hv with h | h
  · exact ⟨(c : ℕ) - a, by omega, by omega, key a c h hac⟩
  · exact ⟨(a : ℕ) - c, by omega, by omega, key c a h hac.symm⟩

lemma psi_eq (w : World) : ∀ t, w.ψ t = (w.U ^ t).mulVec (w.ψ 0) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    rw [w.hψ k, ih, Matrix.mulVec_mulVec, ← pow_succ']

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, -, σ, hstep, -, hreal⟩ := h
  obtain ⟨i0, c0, -, h0⟩ := hreal 0
  obtain ⟨p, hp1, hp2, hfix⟩ := exists_return σ i0
  obtain ⟨e, he, hUp⟩ := ont_iter w b σ hstep p i0
  rw [hfix] at hUp
  refine ⟨p, hp1, hp2, e, he, fun t => ?_⟩
  rw [psi_eq w (t + p), psi_eq w t, pow_add, ← Matrix.mulVec_mulVec, h0,
    Matrix.mulVec_smul, hUp]
  simp only [Matrix.mulVec_smul, smul_smul]
  rw [mul_comm]

def cexU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]

def cexψ (t : ℕ) : Fin 2 → ℂ := ![3 / 5, 4 / 5 * Complex.I ^ t]

lemma cexU_unitary : cexU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cexU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.diagonal_apply, Matrix.one_apply]

lemma cexψ_step : ∀ t, cexψ (t + 1) = cexU.mulVec (cexψ t) := by
  intro t
  ext j
  fin_cases j <;> simp [cexψ, cexU, Matrix.mulVec_diagonal, pow_succ] <;> ring

lemma cexψ_norm : ∑ i, ‖cexψ 0 i‖ ^ 2 = 1 := by
  norm_num [cexψ, Fin.sum_univ_two]

def cexWorld : World where
  n := 2
  U := cexU
  hU := cexU_unitary
  ψ := cexψ
  hψ := cexψ_step
  hnorm := cexψ_norm
  m := 0
  A := fun k => k.elim0
  hA := fun k => k.elim0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨cexWorld, ?_⟩
  rintro ⟨p, hp1, hp2, d, -, hd⟩
  have hp2' : p ≤ 2 := hp2
  clear hp2
  have h : cexψ (0 + p) = d • cexψ 0 := hd 0
  have e0 : cexψ (0 + p) 0 = (d • cexψ 0) 0 := congrFun h 0
  have e1 : cexψ (0 + p) 1 = (d • cexψ 0) 1 := congrFun h 1
  simp only [cexψ, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, zero_add, pow_zero, mul_one] at e0 e1
  have hd1 : d = 1 := by linear_combination (-5 / 3 : ℂ) * e0
  have hIp : Complex.I ^ p = 1 := by linear_combination (5 / 4 : ℂ) * e1 + hd1
  interval_cases p <;> norm_num [Complex.ext_iff, Complex.I_sq] at hIp
