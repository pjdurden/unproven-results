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
/-- Exact recurrence: within `n` Planck ticks the actual state of the universe returns
to itself up to a global phase, and from then on repeats with that period forever. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, -, σ, hstep, -, hreal⟩ := h
  obtain ⟨i0, c0, hc0, h0⟩ := hreal 0
  have traj : ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • b ((σ ^ t) i0) := by
    intro t
    induction t with
    | zero =>
      refine ⟨c0, hc0, ?_⟩
      rw [pow_zero, Equiv.Perm.one_apply]
      exact h0
    | succ t ih =>
      obtain ⟨c, hc, hct⟩ := ih
      obtain ⟨d, hd, hU⟩ := hstep ((σ ^ t) i0)
      refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
      rw [w.hψ t, hct, Matrix.mulVec_smul, hU, smul_smul, pow_succ',
        Equiv.Perm.mul_apply]
  have hc0ne : c0 ≠ 0 := by
    rintro rfl
    simp at hc0
  have key : ∀ a e : ℕ, a < e → e ≤ w.n → (σ ^ a) i0 = (σ ^ e) i0 → Result w := by
    intro a e hae hen heq
    have hfix : (σ ^ (e - a)) i0 = i0 := by
      apply (σ ^ a).injective
      rw [show (σ ^ a) ((σ ^ (e - a)) i0) = (σ ^ (a + (e - a))) i0 by
        rw [pow_add, Equiv.Perm.mul_apply]]
      rw [Nat.add_sub_cancel' hae.le, heq]
    obtain ⟨cp, hcp, hp⟩ := traj (e - a)
    rw [hfix] at hp
    refine ⟨e - a, by omega, by omega, cp * c0⁻¹, ?_, ?_⟩
    · rw [norm_mul, norm_inv, hcp, hc0, inv_one, one_mul]
    · have hbase : w.ψ (e - a) = (cp * c0⁻¹) • w.ψ 0 := by
        rw [hp, h0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0ne, mul_one]
      intro t
      induction t with
      | zero => rw [zero_add]; exact hbase
      | succ t ih =>
        rw [show t + 1 + (e - a) = (t + (e - a)) + 1 by omega, w.hψ (t + (e - a)), ih,
          Matrix.mulVec_smul, ← w.hψ t]
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (w.n + 1) => (σ ^ (k : ℕ)) i0) (by simp)
  have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hxy' with h | h
  · exact key x y h (by have := y.isLt; omega) hfxy
  · exact key y x h (by have := x.isLt; omega) hfxy.symm

def recU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]

def recψ (t : ℕ) : Fin 2 → ℂ := ![((3/5 : ℝ) : ℂ), Complex.I ^ t * ((4/5 : ℝ) : ℂ)]

lemma recU_mem : recU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, recU, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simp
  · first
      | simp [Pi.star_apply, Complex.star_def, Complex.conj_I]
      | simp [Complex.ext_iff, Pi.star_apply, Complex.star_def]

lemma rec_step (t : ℕ) : recψ (t + 1) = recU.mulVec (recψ t) := by
  funext j
  rw [recU, Matrix.mulVec_diagonal]
  fin_cases j
  · show ((3/5 : ℝ) : ℂ) = 1 * ((3/5 : ℝ) : ℂ)
    rw [one_mul]
  · show Complex.I ^ (t + 1) * ((4/5 : ℝ) : ℂ)
        = Complex.I * (Complex.I ^ t * ((4/5 : ℝ) : ℂ))
    ring

lemma rec_norm : ∑ i, ‖recψ 0 i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  show ‖((3/5 : ℝ) : ℂ)‖ ^ 2 + ‖Complex.I ^ 0 * ((4/5 : ℝ) : ℂ)‖ ^ 2 = 1
  rw [pow_zero, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  norm_num

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := recU
            hU := recU_mem
            ψ := recψ
            hψ := rec_step
            hnorm := rec_norm
            m := 0
            A := fun k => k.elim0
            hA := fun k => k.elim0 }, ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨p, hp1, hp2, c, -, h⟩ := hR
  have hp2' : p ≤ 2 := hp2
  have h' : ∀ t, recψ (t + p) = c • recψ t := h
  have e0 : ((3/5 : ℝ) : ℂ) = c * ((3/5 : ℝ) : ℂ) := congrFun (h' 0) 0
  have e1 : Complex.I ^ (0 + p) * ((4/5 : ℝ) : ℂ)
      = c * (Complex.I ^ 0 * ((4/5 : ℝ) : ℂ)) := congrFun (h' 0) 1
  have h35 : ((3/5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have h45 : ((4/5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have hc : c = 1 := mul_right_cancel₀ h35 (e0.symm.trans (one_mul _).symm)
  rw [hc, zero_add, pow_zero, one_mul, one_mul] at e1
  have hIp : Complex.I ^ p = 1 := mul_right_cancel₀ h45 (e1.trans (one_mul _).symm)
  interval_cases p
  · rw [pow_one] at hIp
    have := congrArg Complex.im hIp
    simp at this
  · rw [Complex.I_sq] at hIp
    norm_num at hIp
