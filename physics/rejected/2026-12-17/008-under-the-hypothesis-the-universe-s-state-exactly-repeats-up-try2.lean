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
/-- Exact recurrence: the actual state of the universe repeats, up to a global phase,
with some period `p` between `1` and the Hilbert-space dimension. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t

-- @@ Proof
/-- Every point of a permutation of `Fin n` returns to itself within `n` steps. -/
lemma orbit_return {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ p, 0 < p ∧ p ≤ n ∧ (σ ^ p) i = i := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨x, y, hxy, hf⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => (σ ^ (k : ℕ)) i) hcard
  have key : ∀ a b : Fin (n + 1), a < b → (σ ^ (a : ℕ)) i = (σ ^ (b : ℕ)) i →
      ∃ p, 0 < p ∧ p ≤ n ∧ (σ ^ p) i = i := by
    intro a b hab h
    have hab' : (a : ℕ) < b := Fin.lt_iff_val_lt_val.mp hab
    refine ⟨(b : ℕ) - a, ?_, ?_, ?_⟩
    · omega
    · have := b.isLt
      omega
    · apply (σ ^ (a : ℕ)).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hab')]
      exact h.symm
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h hf
  · exact key y x h hf.symm

lemma starI : star Complex.I = -Complex.I := Complex.conj_I

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, -, σ, hdet, -, hreal⟩ := h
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
      obtain ⟨d, hd, hUb⟩ := hdet ((σ ^ t) i0)
      refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
      rw [w.hψ t, hct, Matrix.mulVec_smul, hUb, smul_smul, pow_succ',
        Equiv.Perm.mul_apply]
  obtain ⟨p, hp0, hpn, hp⟩ := orbit_return σ i0
  obtain ⟨cp, hcp, hψp⟩ := traj p
  rw [hp] at hψp
  have hc0ne : c0 ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hc0
    exact zero_ne_one hc0
  refine ⟨p, hp0, hpn, cp * c0⁻¹, ?_, ?_⟩
  · rw [norm_mul, norm_inv, hcp, hc0]
    norm_num
  · intro t
    induction t with
    | zero =>
      rw [zero_add, hψp, h0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0ne, mul_one]
    | succ t ih =>
      rw [show t + 1 + p = (t + p) + 1 by omega, w.hψ, w.hψ, ih, Matrix.mulVec_smul]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := Matrix.diagonal ![1, Complex.I]
            hU := by
              rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
                Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
              ext i j
              fin_cases i <;> fin_cases j <;>
                simp [Matrix.diagonal_apply, Matrix.one_apply, starI]
            ψ := fun t => ![((3/5 : ℝ) : ℂ), Complex.I ^ t * ((4/5 : ℝ) : ℂ)]
            hψ := fun t => by
              funext i
              fin_cases i <;> simp [Matrix.mulVec_diagonal] <;> ring
            hnorm := by
              rw [Fin.sum_univ_two]
              show ‖((3/5 : ℝ) : ℂ)‖ ^ 2 + ‖Complex.I ^ 0 * ((4/5 : ℝ) : ℂ)‖ ^ 2 = 1
              rw [pow_zero, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
              norm_num
            m := 0
            A := fun k => k.elim0
            hA := fun k => k.elim0 }, ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨p, hp0, hp2, c, -, h⟩ := hR
  have hp2' : p ≤ 2 := hp2
  have e0 : ((3/5 : ℝ) : ℂ) = c * ((3/5 : ℝ) : ℂ) := congrFun (h 0) 0
  have e1 : Complex.I ^ (0 + p) * ((4/5 : ℝ) : ℂ)
      = c * (Complex.I ^ 0 * ((4/5 : ℝ) : ℂ)) := congrFun (h 0) 1
  have h35 : ((3/5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have h45 : ((4/5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have hc : c = 1 := mul_right_cancel₀ h35 (e0.symm.trans (one_mul _).symm)
  subst hc
  rw [zero_add, pow_zero, one_mul, one_mul] at e1
  have hI : Complex.I ^ p = 1 := mul_right_cancel₀ h45 (e1.trans (one_mul _).symm)
  interval_cases p
  · have := congrArg Complex.im hI
    norm_num at this
  · have := congrArg Complex.re hI
    norm_num at this
