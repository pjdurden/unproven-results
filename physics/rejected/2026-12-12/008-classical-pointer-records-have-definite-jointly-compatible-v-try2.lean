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
/-- Heisenberg-picture pointer observable: pointer `k` read `s` ticks later. -/
def heis (w : World) (k : Fin w.m) (s : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ s) * w.A k * w.U ^ s

def Result (w : World) : Prop :=
  (∀ (k l : Fin w.m) (s r : ℕ), heis w k s * heis w l r = heis w l r * heis w k s) ∧
  (∀ (t : ℕ) (k : Fin w.m) (s : ℕ), ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t)

-- @@ Proof
lemma pow_step {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → Fin n → ℂ)
    (σ : Equiv.Perm (Fin n))
    (h : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ U.mulVec (b i) = c • b (σ i)) :
    ∀ s i, ∃ c : ℂ, (U ^ s).mulVec (b i) = c • b ((σ ^ s) i) := by
  intro s
  induction s with
  | zero => intro i; exact ⟨1, by simp⟩
  | succ s ih =>
    intro i
    obtain ⟨c, hc⟩ := ih i
    obtain ⟨d, -, hd⟩ := h ((σ ^ s) i)
    refine ⟨c * d, ?_⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hd, smul_smul,
      pow_succ', Equiv.Perm.mul_apply]

lemma heis_eigen (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (hobs : ∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i) :
    ∀ k s i, ∃ μ : ℂ, (heis w k s).mulVec (b i) = μ • b i := by
  intro k s i
  obtain ⟨c, hc⟩ := pow_step w.U b σ hstep s i
  obtain ⟨μ, hμ⟩ := hobs k ((σ ^ s) i)
  have hu : star (w.U ^ s) * w.U ^ s = 1 := by
    have hmem : w.U ^ s ∈ Matrix.unitaryGroup (Fin w.n) ℂ := pow_mem w.hU s
    exact Matrix.mem_unitaryGroup_iff'.mp hmem
  refine ⟨μ, ?_⟩
  have h1 : (w.A k).mulVec ((w.U ^ s).mulVec (b i)) = μ • (w.U ^ s).mulVec (b i) := by
    rw [hc, Matrix.mulVec_smul, hμ, smul_comm]
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]

lemma eq_zero_of_basis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : ∀ i, X.mulVec (b i) = 0) : X = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℂ, ∀ k i, B k i = b i k :=
    ⟨Matrix.of fun k i => b i k, fun _ _ => rfl⟩
  have hBB : star B * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, hB, Matrix.one_apply]
    exact hb i j
  have hmem : B ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hBB
  have hBB' : B * star B = 1 := Matrix.mem_unitaryGroup_iff.mp hmem
  have hXB : X * B = 0 := by
    ext k i
    have hk := congrFun (hX i) k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
    simp only [Matrix.mul_apply, hB, Matrix.zero_apply]
    exact hk
  calc X = X * B * star B := by rw [Matrix.mul_assoc, hBB', Matrix.mul_one]
    _ = 0 := by rw [hXB, Matrix.zero_mul]

lemma comm_of_basis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i)
    (hN : ∀ i, ∃ ν : ℂ, N.mulVec (b i) = ν • b i) : M * N = N * M := by
  have h := eq_zero_of_basis b hb (M * N - N * M) (fun i => by
    obtain ⟨μ, hμ⟩ := hM i
    obtain ⟨ν, hν⟩ := hN i
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, hμ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hμ, hν, smul_smul, smul_smul,
      mul_comm, sub_self])
  exact sub_eq_zero.mp h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, hb, σ, hstep, hobs, hreal⟩ := h
  have he := heis_eigen w b σ hstep hobs
  refine ⟨fun k l s r => comm_of_basis b hb _ _ (he k s) (he l r), ?_⟩
  intro t k s
  obtain ⟨i, c, -, hψ⟩ := hreal t
  obtain ⟨μ, hμ⟩ := he k s i
  exact ⟨μ, by rw [hψ, Matrix.mulVec_smul, hμ, smul_comm]⟩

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
  obtain ⟨μ, hμ⟩ := h.2 0 (0 : Fin 1) 0
  have h1 : sxObs.mulVec upState = μ • upState := by
    have hh := hμ
    simp only [heis, pow_zero, star_one, one_mul, mul_one] at hh
    exact hh
  have h2 := congrFun h1 1
  simp [sxObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
