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
/-- Heisenberg-picture observable: `M` evolved by `t` elementary time steps. -/
def heis (w : World) (t : ℕ) (M : Matrix (Fin w.n) (Fin w.n) ℂ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star w.U ^ t * M * w.U ^ t

/-- All pointer observables, read at any two times, commute. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ t s : ℕ,
    heis w t (w.A k) * heis w s (w.A l) = heis w s (w.A l) * heis w t (w.A k)

-- @@ Proof
/-- Every vector of the family `b` is an eigenvector of `M`. -/
def Diag {n : ℕ} (b : Fin n → Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i

lemma ext_of_onb {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, M.mulVec (b i) = N.mulVec (b i)) :
    M = N := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℂ, ∀ k i, B k i = b i k :=
    ⟨Matrix.of fun k i => b i k, fun _ _ => rfl⟩
  have h1 : Matrix.conjTranspose B * B = 1 := by
    ext i j
    first
    | (rw [Matrix.mul_apply, Matrix.one_apply]
       simp only [Matrix.conjTranspose_apply, hB]
       exact hb i j)
    | simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, hB] using hb i j
  have h2 : B * Matrix.conjTranspose B = 1 := by
    first
    | exact mul_eq_one_comm.mp h1
    | exact Matrix.mul_eq_one_comm.mp h1
    | (rw [← Matrix.inv_eq_left_inv h1]
       exact Matrix.mul_nonsing_inv B (Matrix.isUnit_det_of_left_inverse h1))
  have h3 : M * B = N * B := by
    ext k i
    have hi := congrFun (h i) k
    first
    | (simp only [Matrix.mulVec, dotProduct] at hi
       rw [Matrix.mul_apply, Matrix.mul_apply]
       simp only [hB]
       exact hi)
    | simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hB] using hi
  calc M = M * (B * Matrix.conjTranspose B) := by rw [h2, Matrix.mul_one]
    _ = N * (B * Matrix.conjTranspose B) := by
        rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc]
    _ = N := by rw [h2, Matrix.mul_one]

lemma diag_comm {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ) (hM : Diag b M) (hN : Diag b N) :
    M * N = N * M := by
  apply ext_of_onb b hb
  intro i
  obtain ⟨μ, hμ⟩ := hM i
  obtain ⟨ν, hν⟩ := hN i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, hμ,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hμ, hν, smul_comm ν μ (b i)]

lemma diag_conj {n : ℕ} (b : Fin n → Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)) (hUU : star U * U = 1)
    (hdet : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ U.mulVec (b i) = c • b (σ i))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : Diag b M) : Diag b (star U * M * U) := by
  intro i
  obtain ⟨c, -, hUb⟩ := hdet i
  obtain ⟨μ, hμ⟩ := hM (σ i)
  refine ⟨μ, ?_⟩
  have key : (star U).mulVec (U.mulVec (b i)) = b i := by
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  rw [hUb, Matrix.mulVec_smul] at key
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUb, Matrix.mulVec_smul, hμ,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm c μ, key]

lemma heis_zero (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) : heis w 0 M = M := by
  simp [heis]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, hb, σ, hdet, hobs, -⟩ := h
  have hUU : star w.U * w.U = 1 := w.hU.1
  have hD : ∀ k t, Diag b (heis w t (w.A k)) := by
    intro k t
    induction t with
    | zero =>
      rw [heis_zero]
      exact hobs k
    | succ t ih =>
      have e : heis w (t + 1) (w.A k) = star w.U * heis w t (w.A k) * w.U := by
        unfold heis
        rw [pow_succ' (star w.U) t, pow_succ w.U t]
        simp only [mul_assoc]
      rw [e]
      exact diag_conj b w.U σ hUU hdet _ ih
  intro k l t s
  exact diag_comm b hb _ _ (hD k t) (hD l s)

/-- Pauli-Z, a second pointer observable. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

lemma sxObs_herm : sxObs.IsHermitian := by
  show sxObs.conjTranspose = sxObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply]

lemma szObs_herm : szObs.IsHermitian := by
  show szObs.conjTranspose = szObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [szObs, Matrix.conjTranspose_apply]

def wNeeds : World where
  n := 2
  U := 1
  hU := one_mem _
  ψ := fun _ => upState
  hψ := fun t => by simp
  hnorm := by simp [upState, Fin.sum_univ_two]
  m := 2
  A := fun k => if k = 0 then sxObs else szObs
  hA := fun k => by
    split_ifs
    exacts [sxObs_herm, szObs_herm]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNeeds, ?_⟩
  intro h
  have h1 := h (0 : Fin 2) (1 : Fin 2) 0 0
  rw [heis_zero, heis_zero] at h1
  have h3 := congrFun (congrFun h1 (0 : Fin 2)) (1 : Fin 2)
  have h4 : (sxObs * szObs) 0 1 = (szObs * sxObs) 0 1 := h3
  norm_num [sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_two] at h4
