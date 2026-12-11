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
/-- Quantum overlap `⟨u, v⟩ = ∑ conj(u k) v k`. -/
def overlap {n : ℕ} (u v : Fin n → ℂ) : ℂ := ∑ k, star (u k) * v k

/-- Any two actual states of the universe, at any two times, are either the same
physical state (equal up to a phase) or perfectly distinguishable (orthogonal). -/
def Result (w : World) : Prop :=
  ∀ s t : ℕ, (∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • w.ψ s) ∨ overlap (w.ψ s) (w.ψ t) = 0

-- @@ Proof
lemma star_mul_self_of_norm_one (c : ℂ) (hc : ‖c‖ = 1) : star c * c = 1 := by
  have key : star c * c = ((‖c‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' c
  rw [key, hc]
  simp

lemma overlap_smul {n : ℕ} (c d : ℂ) (u v : Fin n → ℂ) :
    overlap (c • u) (d • v) = (star c * d) * overlap u v := by
  unfold overlap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h s t
  unfold Hypothesis at h
  obtain ⟨b, horth, σ, -, -, hreal⟩ := h
  obtain ⟨i, c, hc, hs⟩ := hreal s
  obtain ⟨j, d, hd, ht⟩ := hreal t
  by_cases hij : i = j
  · left
    refine ⟨d * star c, ?_, ?_⟩
    · rw [norm_mul, norm_star, hc, hd, mul_one]
    · rw [ht, hs, smul_smul, mul_assoc, star_mul_self_of_norm_one c hc, mul_one, hij]
  · right
    rw [hs, ht, overlap_smul]
    unfold overlap
    rw [horth i j]
    simp [hij]

/-- Initial state `(3/5, 4/5)`, a superposition. -/
def swapV0 : Fin 2 → ℂ := ![3/5, 4/5]

lemma norm_three_fifths : ‖(3/5 : ℂ)‖ = 3/5 := by
  have e : (3/5 : ℂ) = ((3/5 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 3/5)]

lemma norm_four_fifths : ‖(4/5 : ℂ)‖ = 4/5 := by
  have e : (4/5 : ℂ) = ((4/5 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 4/5)]

lemma star_three_fifths : star (3/5 : ℂ) = 3/5 := by
  simp

lemma star_four_fifths : star (4/5 : ℂ) = 4/5 := by
  simp

lemma overlap_two (u v : Fin 2 → ℂ) :
    overlap u v = star (u 0) * v 0 + star (u 1) * v 1 := by
  unfold overlap
  rw [Fin.sum_univ_two]

lemma sxObs_unitary : sxObs ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sxObs, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

lemma swapV0_norm : ∑ i, ‖swapV0 i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  change ‖(3/5 : ℂ)‖ ^ 2 + ‖(4/5 : ℂ)‖ ^ 2 = 1
  rw [norm_three_fifths, norm_four_fifths]
  norm_num

/-- A qubit flipped by Pauli-X each tick, starting in a genuine superposition. -/
def swapWorld : World where
  n := 2
  U := sxObs
  hU := sxObs_unitary
  ψ := fun t => (sxObs ^ t).mulVec swapV0
  hψ := fun t => by
    show (sxObs ^ (t + 1)).mulVec swapV0 = sxObs.mulVec ((sxObs ^ t).mulVec swapV0)
    rw [pow_succ', Matrix.mulVec_mulVec]
  hnorm := by
    show ∑ i, ‖(sxObs ^ 0).mulVec swapV0 i‖ ^ 2 = 1
    simp only [pow_zero, Matrix.one_mulVec]
    exact swapV0_norm
  m := 0
  A := fun k => k.elim0
  hA := fun k => k.elim0

lemma swapWorld_ψ0 : swapWorld.ψ 0 = swapV0 := by
  show (sxObs ^ 0).mulVec swapV0 = swapV0
  rw [pow_zero, Matrix.one_mulVec]

lemma swapWorld_ψ1 : swapWorld.ψ 1 = ![(4/5 : ℂ), 3/5] := by
  show (sxObs ^ 1).mulVec swapV0 = ![(4/5 : ℂ), 3/5]
  rw [pow_one]
  ext i
  fin_cases i <;> simp [sxObs, swapV0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨swapWorld, ?_⟩
  intro h
  rcases h 0 1 with ⟨c, -, h1⟩ | h0
  · rw [swapWorld_ψ0, swapWorld_ψ1] at h1
    have e0 : (4/5 : ℂ) = c * (3/5) := congrFun h1 0
    have e1 : (3/5 : ℂ) = c * (4/5) := congrFun h1 1
    have h7 : (7 : ℂ) = 0 := by linear_combination 20 * e0 - 15 * e1
    norm_num at h7
  · rw [swapWorld_ψ0, swapWorld_ψ1] at h0
    have h0' : overlap (n := 2) swapV0 ![(4/5 : ℂ), 3/5] = 0 := h0
    rw [overlap_two] at h0'
    change star (3/5 : ℂ) * (4/5) + star (4/5 : ℂ) * (3/5) = 0 at h0'
    rw [star_three_fifths, star_four_fifths] at h0'
    norm_num at h0'
