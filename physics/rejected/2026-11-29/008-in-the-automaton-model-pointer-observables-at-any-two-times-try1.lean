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
/-- Heisenberg-picture pointer observable `k` after `t` Planck ticks: `(U^t)† A_k U^t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  Matrix.conjTranspose (w.U ^ t) * w.A k * w.U ^ t

/-- All pointer observables, at all pairs of times, commute. -/
def Result (w : World) : Prop :=
  ∀ (k l : Fin w.m) (s t : ℕ), heis w k s * heis w l t = heis w l t * heis w k s

-- @@ Proof
lemma ext_of_onb {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, M.mulVec (b i) = N.mulVec (b i)) :
    M = N := by
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k i => b i k
  have hMB : M * B = N * B := by
    ext k i
    have := congrFun (h i) k
    simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hBB : B.conjTranspose * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hb i j, Matrix.one_apply]
  have hBB' : B * B.conjTranspose = 1 := by
    first
    | (have hdet : IsUnit B.det := Matrix.isUnit_det_of_left_inverse hBB
       have hinv : B⁻¹ = B.conjTranspose := Matrix.inv_eq_left_inv hBB
       rw [← hinv]
       exact Matrix.mul_nonsing_inv B hdet)
    | exact Matrix.mul_eq_one_comm.mp hBB
    | exact mul_eq_one_comm.mp hBB
  calc M = M * (B * B.conjTranspose) := by rw [hBB', Matrix.mul_one]
    _ = (M * B) * B.conjTranspose := by rw [Matrix.mul_assoc]
    _ = (N * B) * B.conjTranspose := by rw [hMB]
    _ = N := by rw [Matrix.mul_assoc, hBB', Matrix.mul_one]

lemma comm_of_common_eigen {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i, ∃ μ : ℂ, X.mulVec (b i) = μ • b i)
    (hY : ∀ i, ∃ μ : ℂ, Y.mulVec (b i) = μ • b i) : X * Y = Y * X := by
  apply ext_of_onb b hb
  intro i
  obtain ⟨μ, hμ⟩ := hX i
  obtain ⟨ν, hν⟩ := hY i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, hμ, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hμ, hν, smul_comm]

lemma pow_onb (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i)) :
    ∀ t i, ∃ c : ℂ, ∃ j, (w.U ^ t).mulVec (b i) = c • b j := by
  intro t
  induction t with
  | zero => intro i; exact ⟨1, i, by simp⟩
  | succ t ih =>
    intro i
    obtain ⟨c, -, hc⟩ := hdet i
    obtain ⟨c', j, hc'⟩ := ih (σ i)
    refine ⟨c * c', j, ?_⟩
    rw [pow_succ, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hc', smul_smul]

lemma pow_unitary (w : World) (t : ℕ) :
    Matrix.conjTranspose (w.U ^ t) * w.U ^ t = 1 := by
  have h : w.U ^ t ∈ Matrix.unitaryGroup (Fin w.n) ℂ := pow_mem w.hU t
  have := Matrix.mem_unitaryGroup_iff'.mp h
  rw [← Matrix.star_eq_conjTranspose]
  exact this

lemma heis_eigen (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (hobs : ∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i) :
    ∀ k t i, ∃ μ : ℂ, (heis w k t).mulVec (b i) = μ • b i := by
  intro k t i
  obtain ⟨c, j, hc⟩ := pow_onb w b σ hdet t i
  obtain ⟨μ, hμ⟩ := hobs k j
  refine ⟨μ, ?_⟩
  have h1 : (w.A k).mulVec ((w.U ^ t).mulVec (b i)) = μ • (w.U ^ t).mulVec (b i) := by
    rw [hc, Matrix.mulVec_smul, hμ, smul_comm]
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, pow_unitary, Matrix.one_mulVec]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, hb, σ, hdet, hobs, -⟩ := h
  intro k l s t
  exact comm_of_common_eigen b hb _ _ (heis_eigen w b σ hdet hobs k s)
    (heis_eigen w b σ hdet hobs l t)

/-- Pauli-Z, a second pointer observable. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

/-- A qubit with trivial dynamics whose pointer observables are σx and σz. -/
def twoObs : World where
  n := 2
  U := 1
  hU := one_mem _
  ψ := fun _ => upState
  hψ := fun t => by simp
  hnorm := by simp [upState, Fin.sum_univ_two]
  m := 2
  A := ![sxObs, szObs]
  hA := fun k => by
    fin_cases k
    · show sxObs.conjTranspose = sxObs
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply]
    · show szObs.conjTranspose = szObs
      ext i j
      fin_cases i <;> fin_cases j <;> simp [szObs, Matrix.conjTranspose_apply]

lemma sx_sz_noncomm : sxObs * szObs ≠ szObs * sxObs := by
  intro e
  have h1 := congrFun (congrFun e 0) 1
  norm_num [sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h1

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoObs, ?_⟩
  intro h
  have h0 := h (⟨0, by show 0 < 2; norm_num⟩ : Fin twoObs.m)
    (⟨1, by show 1 < 2; norm_num⟩ : Fin twoObs.m) 0 0
  simp only [heis, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h0
  have e : sxObs * szObs = szObs * sxObs := h0
  exact sx_sz_noncomm e
