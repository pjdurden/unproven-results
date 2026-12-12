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
  ∃ p : ℕ, 0 < p ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t

-- @@ Proof
theorem psi_iter (w : World) (t : ℕ) :
    ∀ p : ℕ, w.ψ (t + p) = (w.U ^ p).mulVec (w.ψ t) := by
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← Nat.add_assoc, w.hψ (t + p), ih, Matrix.mulVec_mulVec, pow_succ']

theorem U_pow_basis (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i)) :
    ∀ p : ℕ, ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ (w.U ^ p).mulVec (b i) = c • b ((σ ^ p) i) := by
  intro p
  induction p with
  | zero => intro i; exact ⟨1, by simp, by simp⟩
  | succ p ih =>
    intro i
    obtain ⟨c, hc, hci⟩ := hdet i
    obtain ⟨c', hc', hci'⟩ := ih (σ i)
    refine ⟨c * c', by rw [norm_mul, hc, hc', mul_one], ?_⟩
    rw [pow_succ, ← Matrix.mulVec_mulVec, hci, Matrix.mulVec_smul, hci', smul_smul,
      pow_succ, Equiv.Perm.mul_apply]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, -, σ, hdet, -, hreal⟩ := h
  obtain ⟨i, c0, -, h0⟩ := hreal 0
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  obtain ⟨c, hc, hci⟩ := U_pow_basis w b σ hdet (orderOf σ) i
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hci
  refine ⟨c, hc, ?_⟩
  intro t
  induction t with
  | zero =>
    rw [psi_iter w 0 (orderOf σ), h0, Matrix.mulVec_smul, hci]
    exact smul_comm _ _ _
  | succ t ih =>
    rw [Nat.add_right_comm t 1 (orderOf σ), w.hψ (t + orderOf σ), ih,
      Matrix.mulVec_smul, ← w.hψ t]

theorem gauss_mod5 : ∀ p : ℕ, ∃ a b : ℤ,
    ((3 : ℂ) + 4 * Complex.I) ^ (p + 1) = ((5 * a + 3 : ℤ) : ℂ) + ((5 * b + 4 : ℤ) : ℂ) * Complex.I := by
  intro p
  induction p with
  | zero => exact ⟨0, 0, by push_cast; ring⟩
  | succ p ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨3 * a - 4 * b - 2, 4 * a + 3 * b + 4, ?_⟩
    rw [pow_succ, h]
    push_cast
    linear_combination (20 * (b : ℂ) + 16) * Complex.I_sq

theorem not_root (p : ℕ) : ((3 : ℂ) + 4 * Complex.I) ^ (p + 1) ≠ 5 ^ (p + 1) := by
  intro h
  obtain ⟨a, b, hab⟩ := gauss_mod5 p
  rw [hab] at h
  have h2 : ((5 * a + 3 : ℤ) : ℂ) + ((5 * b + 4 : ℤ) : ℂ) * Complex.I
      = ((5 ^ (p + 1) : ℤ) : ℂ) := h.trans (by norm_num)
  have h3 := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h3
  have h4 : (5 * a + 3 : ℤ) = 5 ^ (p + 1) := Int.cast_inj.mp h3
  rw [pow_succ] at h4
  generalize (5 : ℤ) ^ p = m at h4
  omega

def zz : ℂ := ⟨3 / 5, 4 / 5⟩

theorem zz_unit : zz * star zz = 1 := by
  have hs : star zz = ⟨3 / 5, -(4 / 5)⟩ := rfl
  rw [hs]
  apply Complex.ext <;> norm_num [zz]

theorem zz_five : (5 : ℂ) * zz = 3 + 4 * Complex.I := by
  apply Complex.ext <;> norm_num [zz]

theorem diag_unitary : Matrix.diagonal ![1, zz] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simp
  · simpa using zz_unit

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := Matrix.diagonal ![1, zz]
            hU := diag_unitary
            ψ := fun t => ![3 / 5, 4 / 5 * zz ^ t]
            hψ := fun t => by
              funext i
              fin_cases i <;> simp [Matrix.mulVec_diagonal] <;> ring
            hnorm := by norm_num [Fin.sum_univ_two]
            m := 0
            A := fun k => k.elim0
            hA := fun k => k.elim0 }, ?_⟩
  rintro ⟨p, hp, c, -, hper⟩
  have h1 : (3 / 5 : ℂ) = c * (3 / 5) := by simpa using congrFun (hper 0) 0
  have h2 : (4 / 5 : ℂ) * zz ^ p = c * (4 / 5) := by simpa using congrFun (hper 0) 1
  have hc : c = 1 := by linear_combination (-5 / 3 : ℂ) * h1
  rw [hc] at h2
  have hz : zz ^ p = 1 := by linear_combination (5 / 4 : ℂ) * h2
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  exact not_root q (by rw [← zz_five, mul_pow, hz, mul_one])
