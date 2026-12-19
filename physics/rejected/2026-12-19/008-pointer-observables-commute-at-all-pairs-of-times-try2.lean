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
/-- The Heisenberg-picture version of observable `A` after `t` Planck ticks. -/
def heis (w : World) (t : ℕ) (A : Matrix (Fin w.n) (Fin w.n) ℂ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * A * w.U ^ t

/-- All pointer observables, taken at any two times, commute. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ s t : ℕ,
    heis w s (w.A k) * heis w t (w.A l) = heis w t (w.A l) * heis w s (w.A k)

-- @@ Proof
lemma pow_mulVec_basis (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i)) :
    ∀ t i, ∃ c : ℂ, (w.U ^ t).mulVec (b i) = c • b ((σ ^ t) i) := by
  intro t
  induction t with
  | zero => intro i; exact ⟨1, by simp⟩
  | succ t ih =>
    intro i
    obtain ⟨c, hc⟩ := ih i
    obtain ⟨d, -, hd⟩ := hdet ((σ ^ t) i)
    refine ⟨c * d, ?_⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hd, smul_smul, pow_succ',
      Equiv.Perm.mul_apply]

lemma star_pow_mul_pow (w : World) (t : ℕ) : star (w.U ^ t) * w.U ^ t = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (pow_mem w.hU t)

lemma heis_eigen (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (hobs : ∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i) :
    ∀ k t i, ∃ μ : ℂ, (heis w t (w.A k)).mulVec (b i) = μ • b i := by
  intro k t i
  obtain ⟨c, hc⟩ := pow_mulVec_basis w b σ hdet t i
  obtain ⟨μ, hμ⟩ := hobs k ((σ ^ t) i)
  refine ⟨μ, ?_⟩
  have hinv : (star (w.U ^ t)).mulVec ((w.U ^ t).mulVec (b i)) = b i := by
    rw [Matrix.mulVec_mulVec, star_pow_mul_pow, Matrix.one_mulVec]
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hμ,
    smul_comm c μ, Matrix.mulVec_smul, ← hc, hinv]

lemma zero_of_basis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (D : Matrix (Fin n) (Fin n) ℂ) (hD : ∀ i, D.mulVec (b i) = 0) : D = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℂ, B = Matrix.of fun r i => b i r := ⟨_, rfl⟩
  have h1 : star B * B = 1 := by
    ext i j
    have := hb i j
    simp only [Matrix.mul_apply, Matrix.star_apply, hB, Matrix.of_apply, Matrix.one_apply]
    exact this
  have h2 : B * star B = 1 := mul_eq_one_comm.mp h1
  have h3 : D * B = 0 := by
    ext r i
    have := congrFun (hD i) r
    simp only [Matrix.mul_apply, hB, Matrix.of_apply, Matrix.zero_apply]
    simpa [Matrix.mulVec, dotProduct] using this
  calc D = D * (B * star B) := by rw [h2, Matrix.mul_one]
    _ = (D * B) * star B := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h3, Matrix.zero_mul]

lemma commute_of_common_eigenbasis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i)
    (hN : ∀ i, ∃ ν : ℂ, N.mulVec (b i) = ν • b i) :
    M * N = N * M := by
  have hz : ∀ i, (M * N - N * M).mulVec (b i) = 0 := by
    intro i
    obtain ⟨μ, hμ⟩ := hM i
    obtain ⟨ν, hν⟩ := hN i
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, hμ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hμ, hν, smul_smul, smul_smul, mul_comm ν μ,
      sub_self]
  exact sub_eq_zero.mp (zero_of_basis b hb _ hz)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, hb, σ, hdet, hobs, -⟩ := h
  intro k l s t
  exact commute_of_common_eigenbasis b hb _ _ (heis_eigen w b σ hdet hobs k s)
    (heis_eigen w b σ hdet hobs l t)

/-- Pauli-Z, a second pointer observable. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

lemma sx_herm : sxObs.IsHermitian := by
  show sxObs.conjTranspose = sxObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply]

lemma sz_herm : szObs.IsHermitian := by
  show szObs.conjTranspose = szObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [szObs, Matrix.conjTranspose_apply]

def needsWorld : World where
  n := 2
  U := 1
  hU := one_mem _
  ψ := fun _ => upState
  hψ := fun t => by simp
  hnorm := by simp [upState, Fin.sum_univ_two]
  m := 2
  A := ![sxObs, szObs]
  hA := by
    intro k
    fin_cases k
    · exact sx_herm
    · exact sz_herm

lemma heis_zero (X : Matrix (Fin needsWorld.n) (Fin needsWorld.n) ℂ) :
    heis needsWorld 0 X = X := by
  simp [heis]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨needsWorld, ?_⟩
  intro h
  have h1 := h (0 : Fin 2) (1 : Fin 2) 0 0
  rw [heis_zero, heis_zero] at h1
  have h3 : sxObs * szObs = szObs * sxObs := h1
  have h2 := congrFun (congrFun h3 (0 : Fin 2)) (1 : Fin 2)
  norm_num [sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h2
