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
/-- Exact recurrence (up to an unobservable global phase) within at most `n` ticks. -/
def Result (w : World) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ T ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + T) = c • w.ψ t

-- @@ Proof
lemma exists_return {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ n ∧ (σ ^ T) i = i := by
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) => (σ ^ (k : ℕ)) i) (by simp)
  have hx := x.isLt
  have hy := y.isLt
  have key : ∀ a d : ℕ, a + d ≤ n → 0 < d → (σ ^ a) i = (σ ^ (a + d)) i →
      ∃ T : ℕ, 1 ≤ T ∧ T ≤ n ∧ (σ ^ T) i = i := by
    intro a d had hd h
    refine ⟨d, hd, by omega, ?_⟩
    apply (σ ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    exact h.symm
  have hne : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x (y - x) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le h.le]; exact hf)
  · exact key y (x - y) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le h.le]; exact hf.symm)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨b, -, σ, hstep, -, hreal⟩ := hw
  obtain ⟨i0, c0, hc0, h0⟩ := hreal 0
  have horb : ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • b ((σ ^ t) i0) := by
    intro t
    induction t with
    | zero => exact ⟨c0, hc0, by rw [pow_zero, Equiv.Perm.one_apply]; exact h0⟩
    | succ t ih =>
      obtain ⟨c, hc, hct⟩ := ih
      obtain ⟨d, hd, hstepd⟩ := hstep ((σ ^ t) i0)
      refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
      rw [w.hψ, hct, Matrix.mulVec_smul, hstepd, smul_smul, pow_succ',
        Equiv.Perm.mul_apply]
  obtain ⟨T, hT1, hT2, hT⟩ := exists_return σ i0
  obtain ⟨cT, hcT, hψT⟩ := horb T
  rw [hT] at hψT
  have hc0ne : c0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    exact zero_ne_one hc0
  refine ⟨T, hT1, hT2, cT * c0⁻¹, by simp [norm_inv, hcT, hc0], ?_⟩
  have hTc : w.ψ T = (cT * c0⁻¹) • w.ψ 0 := by
    rw [hψT, h0, smul_smul, inv_mul_cancel_right₀ hc0ne]
  intro t
  induction t with
  | zero => rw [zero_add]; exact hTc
  | succ t ih =>
    rw [show t + 1 + T = (t + T) + 1 by omega, w.hψ, w.hψ, ih, Matrix.mulVec_smul]

def U2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, Complex.I]]

def ψ2 (t : ℕ) : Fin 2 → ℂ := ![((3/5 : ℝ) : ℂ), ((4/5 : ℝ) : ℂ) * Complex.I ^ t]

lemma U2_unitary : U2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.conj_I]

def wNeeds : World where
  n := 2
  U := U2
  hU := U2_unitary
  ψ := ψ2
  hψ := fun t => by
    ext i
    fin_cases i <;> simp [U2, ψ2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  hnorm := by
    rw [Fin.sum_univ_two]
    show ‖((3/5 : ℝ) : ℂ)‖ ^ 2 + ‖((4/5 : ℝ) : ℂ) * Complex.I ^ 0‖ ^ 2 = 1
    rw [pow_zero, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 3/5 by norm_num),
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 4/5 by norm_num)]
    norm_num
  m := 0
  A := fun k => k.elim0
  hA := fun k => k.elim0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNeeds, ?_⟩
  rintro ⟨T, hT1, hT2, c, -, hc⟩
  have h00 := hc 0
  rw [zero_add] at h00
  have h : ψ2 T = c • ψ2 0 := h00
  have e0 : ((3/5 : ℝ) : ℂ) = c * ((3/5 : ℝ) : ℂ) := congrFun h 0
  have e1 : ((4/5 : ℝ) : ℂ) * Complex.I ^ T = c * (((4/5 : ℝ) : ℂ) * Complex.I ^ 0) :=
    congrFun h 1
  have hx : ((3/5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have hy : ((4/5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have hc1 : c = 1 := mul_right_cancel₀ hx (by rw [one_mul]; exact e0.symm)
  subst hc1
  rw [pow_zero, mul_one, one_mul] at e1
  have hI : Complex.I ^ T = 1 := mul_left_cancel₀ hy (e1.trans (mul_one _).symm)
  have hT2' : T ≤ 2 := hT2
  interval_cases T
  all_goals (have h' := congrArg Complex.re hI; norm_num [Complex.I_sq] at h')
