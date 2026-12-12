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
/-- Exact quantum revival: the actual state of the universe repeats, up to a global phase,
with some period `T` between `1` and the Hilbert-space dimension `n`. -/
def Result (w : World) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ T ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + T) = c • w.ψ t

-- @@ Proof
theorem orbit (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (i0 : Fin w.n) (c0 : ℂ) (h0 : w.ψ 0 = c0 • b i0) (hc0 : ‖c0‖ = 1) :
    ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • b ((σ ^ t) i0) := by
  intro t
  induction t with
  | zero => exact ⟨c0, hc0, by simpa using h0⟩
  | succ t ih =>
    obtain ⟨c, hc, ht⟩ := ih
    obtain ⟨d, hd, hU⟩ := hstep ((σ ^ t) i0)
    refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
    rw [w.hψ, ht, Matrix.mulVec_smul, hU, smul_smul, pow_succ', Equiv.Perm.mul_apply]

theorem perm_return {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ n ∧ (σ ^ T) i = i := by
  have key : ∀ a b : ℕ, a < b → b ≤ n → (σ ^ a) i = (σ ^ b) i →
      ∃ T : ℕ, 1 ≤ T ∧ T ≤ n ∧ (σ ^ T) i = i := by
    intro a b hab hb he
    refine ⟨b - a, by omega, by omega, ?_⟩
    have hs : σ ^ b = σ ^ a * σ ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le]
    rw [hs, Equiv.Perm.mul_apply] at he
    exact (σ ^ a).injective he.symm
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => (σ ^ (k : ℕ)) i) (by simp)
  have heq' : (σ ^ (a : ℕ)) i = (σ ^ (b : ℕ)) i := heq
  have hne : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  have ha := a.isLt
  have hb := b.isLt
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key a b h (by omega) heq'
  · exact key b a h (by omega) heq'.symm

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, _horth, σ, hstep, _hobs, hreal⟩ := h
  obtain ⟨i0, c0, hc0, h0⟩ := hreal 0
  obtain ⟨T, hT1, hTn, hTi⟩ := perm_return σ i0
  obtain ⟨cT, hcT, hT⟩ := orbit w b σ hstep i0 c0 h0 hc0 T
  rw [hTi] at hT
  have hc0ne : c0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    exact zero_ne_one hc0
  refine ⟨T, hT1, hTn, cT * c0⁻¹, ?_, ?_⟩
  · rw [norm_mul, norm_inv, hcT, hc0]
    norm_num
  · intro t
    induction t with
    | zero =>
      rw [zero_add, hT, h0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0ne, mul_one]
    | succ t ih =>
      rw [show t + 1 + T = (t + T) + 1 by omega, w.hψ (t + T), ih, Matrix.mulVec_smul,
        w.hψ t]

/-- Counterexample dynamics: `diag(1, i)`. -/
def cU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]

/-- Counterexample state: a genuine superposition of the two eigenstates of `cU`. -/
def cpsi (t : ℕ) : Fin 2 → ℂ := ![3 / 5, 4 / 5 * Complex.I ^ t]

theorem cU_unitary : cU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, cU, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [Complex.star_def, Complex.conj_I]

theorem cpsi_step (t : ℕ) : cpsi (t + 1) = cU.mulVec (cpsi t) := by
  funext i
  rw [cU, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [cpsi] <;> ring

theorem cpsi_norm : ∑ i, ‖cpsi 0 i‖ ^ 2 = 1 := by
  norm_num [cpsi, Fin.sum_univ_two, norm_div]

/-- The counterexample world. -/
def cw : World where
  n := 2
  U := cU
  hU := cU_unitary
  ψ := cpsi
  hψ := cpsi_step
  hnorm := cpsi_norm
  m := 0
  A := fun k => k.elim0
  hA := fun k => k.elim0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨cw, ?_⟩
  rintro ⟨T, hT1, hT2, c, -, h⟩
  have hT2' : T ≤ 2 := hT2
  have h' : ∀ t, cpsi (t + T) = c • cpsi t := h
  have h0 : (3 / 5 : ℂ) = c * (3 / 5) := by simpa [cpsi] using congrFun (h' 0) 0
  have hc : c = 1 := by linear_combination (-(5 / 3 : ℂ)) * h0
  interval_cases T
  · have h1 : (4 / 5 : ℂ) * Complex.I = c * (4 / 5) := by
      simpa [cpsi] using congrFun (h' 0) 1
    have hI : Complex.I = 1 := by linear_combination (5 / 4 : ℂ) * h1 + hc
    have him := congrArg Complex.im hI
    simp at him
  · have h1 : (4 / 5 : ℂ) * Complex.I ^ 2 = c * (4 / 5) := by
      simpa [cpsi] using congrFun (h' 0) 1
    have hbad : (-1 : ℂ) = 1 := by
      linear_combination (5 / 4 : ℂ) * h1 + hc - Complex.I_sq
    norm_num at hbad
