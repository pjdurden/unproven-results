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
/-- In every world: all pointer observables commute pairwise, and at every tick the actual
state is an eigenstate of every pointer observable (sharp, dispersion-free outcomes). -/
def Result (w : World) : Prop :=
  (∀ k l, w.A k * w.A l = w.A l * w.A k) ∧
  (∀ t k, ∃ μ : ℂ, (w.A k).mulVec (w.ψ t) = μ • w.ψ t)

-- @@ Proof
lemma BhB {n : ℕ} (b : Fin n → Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (hcol : ∀ r i, B r i = b i r)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0) :
    B.conjTranspose * B = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, hcol]
  exact hb i j

lemma col_eq {n : ℕ} (b : Fin n → Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hcol : ∀ r i, B r i = b i r)
    (h : ∀ i, M.mulVec (b i) = μ i • b i) :
    M * B = B * Matrix.diagonal μ := by
  ext r i
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [hcol]
  have this := congrFun (h i) r
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [mul_comm (b i r) (μ i), ← this]
  rfl

lemma BBh {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (h1 : B.conjTranspose * B = 1) :
    B * B.conjTranspose = 1 := by
  first
    | exact Matrix.mul_eq_one_comm.mp h1
    | exact mul_eq_one_comm.mp h1
    | (rw [← Matrix.inv_eq_left_inv h1]
       exact Matrix.mul_nonsing_inv B (Matrix.isUnit_det_of_left_inverse h1))

lemma conj_comm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.conjTranspose * B = 1)
    (d e : Fin n → ℂ) :
    (B * Matrix.diagonal d * B.conjTranspose) * (B * Matrix.diagonal e * B.conjTranspose)
      = (B * Matrix.diagonal e * B.conjTranspose) * (B * Matrix.diagonal d * B.conjTranspose) := by
  have key : ∀ d e : Fin n → ℂ,
      (B * Matrix.diagonal d * B.conjTranspose) * (B * Matrix.diagonal e * B.conjTranspose)
        = B * Matrix.diagonal (fun i => d i * e i) * B.conjTranspose := by
    intro d e
    calc (B * Matrix.diagonal d * B.conjTranspose) * (B * Matrix.diagonal e * B.conjTranspose)
        = B * Matrix.diagonal d * (B.conjTranspose * B) * Matrix.diagonal e
            * B.conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = B * Matrix.diagonal (fun i => d i * e i) * B.conjTranspose := by
          rw [hB, Matrix.mul_one, Matrix.mul_assoc B, Matrix.diagonal_mul_diagonal]
  have hde : (fun i => d i * e i) = (fun i => e i * d i) := funext fun i => mul_comm _ _
  rw [key, key, hde]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, hb, σ, -, hobs, hreal⟩ := h
  refine ⟨?_, ?_⟩
  · choose μ hμ using hobs
    obtain ⟨B, hcol⟩ : ∃ B : Matrix (Fin w.n) (Fin w.n) ℂ, ∀ r i, B r i = b i r :=
      ⟨Matrix.of (fun r i => b i r), fun _ _ => rfl⟩
    have h1 : B.conjTranspose * B = 1 := BhB b B hcol hb
    have h2 : B * B.conjTranspose = 1 := BBh B h1
    have hrep : ∀ k, w.A k = B * Matrix.diagonal (μ k) * B.conjTranspose := by
      intro k
      calc w.A k = w.A k * (B * B.conjTranspose) := by rw [h2, Matrix.mul_one]
        _ = (w.A k * B) * B.conjTranspose := by rw [Matrix.mul_assoc]
        _ = B * Matrix.diagonal (μ k) * B.conjTranspose := by
          rw [col_eq b B (w.A k) (μ k) hcol (hμ k)]
    intro k l
    rw [hrep k, hrep l]
    exact conj_comm B h1 (μ k) (μ l)
  · intro t k
    obtain ⟨i, c, -, hc⟩ := hreal t
    obtain ⟨μ, hμ⟩ := hobs k i
    exact ⟨μ, by rw [hc, Matrix.mulVec_smul, hμ, smul_comm]⟩

theorem needs : ∃ w, ¬ Result w := by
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
  obtain ⟨-, hdef⟩ := h
  obtain ⟨μ, hμ⟩ := hdef 0 0
  have h1 : sxObs.mulVec upState = μ • upState := hμ
  have h2 := congrFun h1 1
  simp [sxObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
