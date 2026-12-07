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
/-- Pointer observable `k` in the Heisenberg picture after `t` Planck ticks. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  (w.U ^ t).conjTranspose * w.A k * w.U ^ t

/-- Any two pointer observables commute, at equal or unequal times. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ t s : ℕ, heis w k t * heis w l s = heis w l s * heis w k t

-- @@ Proof
lemma eq_of_onb {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, X.mulVec (b i) = Y.mulVec (b i)) :
    X = Y := by
  have hM : Matrix.of b * (Matrix.of b).conjTranspose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∑ k, Matrix.of b i k * (Matrix.of b).conjTranspose k j
        = ∑ k, star (b j k) * b i k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, mul_comm]
    rw [h1, hb j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hM' : (Matrix.of b).conjTranspose * Matrix.of b = 1 := by
    first
      | exact mul_eq_one_comm.mp hM
      | exact Matrix.mul_eq_one_comm.mp hM
      | exact (Matrix.mul_eq_one_comm (Matrix.of b) _).mp hM
      | (letI := Matrix.invertibleOfRightInverse (Matrix.of b) _ hM
         have e : ⅟(Matrix.of b) = (Matrix.of b).conjTranspose := invOf_eq_right_inv hM
         rw [← e]
         exact invOf_mul_self _)
  have hT : (Matrix.of b).transpose * ((Matrix.of b).conjTranspose).transpose = 1 := by
    rw [← Matrix.transpose_mul, hM', Matrix.transpose_one]
  have hXY : X * (Matrix.of b).transpose = Y * (Matrix.of b).transpose := by
    ext r i
    have := congrFun (h i) r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  calc X = X * ((Matrix.of b).transpose * ((Matrix.of b).conjTranspose).transpose) := by
          rw [hT, Matrix.mul_one]
    _ = Y * ((Matrix.of b).transpose * ((Matrix.of b).conjTranspose).transpose) := by
          rw [← Matrix.mul_assoc, hXY, Matrix.mul_assoc]
    _ = Y := by rw [hT, Matrix.mul_one]

lemma pow_perm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → Fin n → ℂ)
    (hstep : ∀ i, ∃ j, ∃ c : ℂ, U.mulVec (b i) = c • b j) :
    ∀ t i, ∃ j, ∃ c : ℂ, (U ^ t).mulVec (b i) = c • b j := by
  intro t
  induction t with
  | zero => intro i; exact ⟨i, 1, by simp⟩
  | succ t ih =>
    intro i
    obtain ⟨j, c, hj⟩ := ih i
    obtain ⟨k, d, hk⟩ := hstep j
    refine ⟨k, c * d, ?_⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec, hj, Matrix.mulVec_smul, hk, smul_smul]

lemma unitary_pow (w : World) (t : ℕ) :
    (w.U ^ t).conjTranspose * w.U ^ t = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp (pow_mem w.hU t)
  rwa [Matrix.star_eq_conjTranspose] at this

lemma heis_eigen (w : World) (b : Fin w.n → Fin w.n → ℂ)
    (hstep : ∀ i, ∃ j, ∃ c : ℂ, w.U.mulVec (b i) = c • b j)
    (hobs : ∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i)
    (k : Fin w.m) (t : ℕ) (i : Fin w.n) :
    ∃ μ : ℂ, (heis w k t).mulVec (b i) = μ • b i := by
  obtain ⟨j, c, hj⟩ := pow_perm w.U b hstep t i
  obtain ⟨μ, hμ⟩ := hobs k j
  refine ⟨μ, ?_⟩
  have hu := unitary_pow w t
  have hA : (w.A k).mulVec ((w.U ^ t).mulVec (b i)) = μ • (w.U ^ t).mulVec (b i) := by
    rw [hj, Matrix.mulVec_smul, hμ]
    exact smul_comm _ _ _
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, hb, σ, hdet, hobs, -⟩ := h
  have hstep : ∀ i, ∃ j, ∃ c : ℂ, w.U.mulVec (b i) = c • b j := by
    intro i
    obtain ⟨c, -, hc⟩ := hdet i
    exact ⟨σ i, c, hc⟩
  intro k l t s
  apply eq_of_onb b hb
  intro i
  obtain ⟨μ, hμ⟩ := heis_eigen w b hstep hobs k t i
  obtain ⟨ν, hν⟩ := heis_eigen w b hstep hobs l s i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, hμ, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hμ, hν]
  exact smul_comm _ _ _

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

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := 1
            hU := one_mem _
            ψ := fun _ => upState
            hψ := fun t => by simp
            hnorm := by simp [upState, Fin.sum_univ_two]
            m := 2
            A := ![sxObs, szObs]
            hA := fun k => by
              fin_cases k
              · exact sx_herm
              · exact sz_herm }, ?_⟩
  intro h
  have h1 := h 0 1 0 0
  have h2 := congrFun (congrFun h1 0) 1
  simp [heis, sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h2
  norm_num at h2
