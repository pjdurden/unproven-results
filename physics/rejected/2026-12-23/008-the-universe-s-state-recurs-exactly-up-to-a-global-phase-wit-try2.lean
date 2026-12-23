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
/-- Exact recurrence: the actual state returns to itself, up to a global phase,
after some number of ticks `L` with `1 ≤ L ≤ n`, and it keeps doing so forever. -/
def Result (w : World) : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ L ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t : ℕ, w.ψ (t + L) = c • w.ψ t

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, -, σ, hstep, -, hreal⟩ := h
  obtain ⟨i0, c0, hc0, hψ0⟩ := hreal 0
  -- the actual state follows the orbit of `i0` under `σ`
  have orbit : ∀ m : ℕ, ∃ d : ℂ, ‖d‖ = 1 ∧ w.ψ m = d • b ((σ ^ m) i0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨c0, hc0, ?_⟩
      rw [pow_zero, Equiv.Perm.one_apply]
      exact hψ0
    | succ m ih =>
      obtain ⟨d, hd, hm⟩ := ih
      obtain ⟨e, he, hU⟩ := hstep ((σ ^ m) i0)
      refine ⟨d * e, by rw [norm_mul, hd, he, one_mul], ?_⟩
      rw [w.hψ m, hm, Matrix.mulVec_smul, hU, smul_smul, pow_succ', Equiv.Perm.mul_apply]
  have hc0ne : c0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc0
    exact zero_ne_one hc0
  have key : ∀ a bb : ℕ, a < bb → bb ≤ w.n → (σ ^ a) i0 = (σ ^ bb) i0 → Result w := by
    intro a bb hab hbn hfab
    have hb : bb = a + (bb - a) := by omega
    have h1 : (σ ^ a) ((σ ^ (bb - a)) i0) = (σ ^ a) i0 := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hb]
      exact hfab.symm
    have hfix : (σ ^ (bb - a)) i0 = i0 := (σ ^ a).injective h1
    obtain ⟨d, hd, hL⟩ := orbit (bb - a)
    rw [hfix] at hL
    refine ⟨bb - a, by omega, by omega, d * c0⁻¹, ?_, ?_⟩
    · rw [norm_mul, norm_inv, hd, hc0, inv_one, one_mul]
    · have hbase : w.ψ (bb - a) = (d * c0⁻¹) • w.ψ 0 := by
        rw [hL, hψ0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0ne, mul_one]
      intro t
      induction t with
      | zero => rw [Nat.zero_add]; exact hbase
      | succ t ih =>
        rw [show t + 1 + (bb - a) = (t + (bb - a)) + 1 by omega, w.hψ (t + (bb - a)), ih,
          Matrix.mulVec_smul, w.hψ t]
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (w.n + 1) => (σ ^ (k : ℕ)) i0) (by simp)
  have hfxy' : (σ ^ (x : ℕ)) i0 = (σ ^ (y : ℕ)) i0 := hfxy
  have hx := x.isLt
  have hy := y.isLt
  have hne : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key x y hlt (by omega) hfxy'
  · exact key y x hlt (by omega) hfxy'.symm

/-- Diagonal unitary `diag(1, i)`. -/
def needU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]

/-- A superposition evolving under `needU`. -/
def needPsi (t : ℕ) : Fin 2 → ℂ := ![3 / 5, Complex.I ^ t * (4 / 5)]

lemma needU_mem : needU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  first
  | (ext i j
     fin_cases i <;> fin_cases j <;>
       simp [needU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
         Matrix.star_apply])
  | (rw [needU, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
     congr 1
     funext i
     fin_cases i <;> simp)
  | (ext i j
     fin_cases i <;> fin_cases j <;>
       simp [needU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
         Matrix.star_apply, Complex.ext_iff])

lemma needPsi_succ (t : ℕ) : needPsi (t + 1) = needU.mulVec (needPsi t) := by
  funext i
  rw [needU, Matrix.mulVec_diagonal]
  fin_cases i
  · first
    | (show (3 / 5 : ℂ) = 1 * (3 / 5); ring)
    | simp [needPsi]
  · first
    | (show Complex.I ^ (t + 1) * (4 / 5) = Complex.I * (Complex.I ^ t * (4 / 5)); ring)
    | (simp [needPsi, pow_succ]; ring)
    | simp [needPsi, pow_succ, mul_comm, mul_left_comm, mul_assoc]

lemma needPsi_norm : ∑ i, ‖needPsi 0 i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  have h3 : ‖needPsi 0 0‖ = 3 / 5 := by
    show ‖(3 / 5 : ℂ)‖ = 3 / 5
    first
    | (rw [show (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)])
    | (rw [show (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)])
    | (simp; norm_num)
  have h4 : ‖needPsi 0 1‖ = 4 / 5 := by
    show ‖Complex.I ^ 0 * (4 / 5 : ℂ)‖ = 4 / 5
    rw [pow_zero, one_mul]
    first
    | (rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)])
    | (rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)])
    | (simp; norm_num)
  rw [h3, h4]
  norm_num

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := needU
            hU := needU_mem
            ψ := needPsi
            hψ := needPsi_succ
            hnorm := needPsi_norm
            m := 0
            A := fun k => k.elim0
            hA := fun k => k.elim0 }, ?_⟩
  intro h
  obtain ⟨L, hL1, hL2, c, -, hrec⟩ := h
  have hL2' : L ≤ 2 := hL2
  have h0 : needPsi (0 + L) = c • needPsi 0 := hrec 0
  have e0 : (3 / 5 : ℂ) = c * (3 / 5) := congrFun h0 0
  have e1 : Complex.I ^ (0 + L) * (4 / 5) = c * (Complex.I ^ 0 * (4 / 5)) := congrFun h0 1
  have hc1 : c = 1 := by linear_combination (-5 / 3 : ℂ) * e0
  rcases (by omega : L = 1 ∨ L = 2) with rfl | rfl
  · have hI : Complex.I = 1 := by linear_combination (5 / 4 : ℂ) * e1 + hc1
    have := congrArg Complex.im hI
    simp at this
  · have h2 : (-2 : ℂ) = 0 := by
      linear_combination (5 / 4 : ℂ) * e1 - Complex.I_sq + hc1
    norm_num at h2
