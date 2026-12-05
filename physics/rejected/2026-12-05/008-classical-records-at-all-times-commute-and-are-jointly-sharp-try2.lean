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
/-- Heisenberg-picture pointer observable `A k` after `t` Planck ticks: `(U†)^t A_k U^t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  (star w.U) ^ t * w.A k * w.U ^ t

/-- All pointer observables at all times commute, and the actual state at any time is a
joint eigenvector of every pointer observable at every time. -/
def Result (w : World) : Prop :=
  (∀ (k l : Fin w.m) (s t : ℕ), Commute (heis w k s) (heis w l t)) ∧
  (∀ (k : Fin w.m) (s t : ℕ), ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t)

-- @@ Proof
lemma eq_zero_of_kills_basis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : ∀ i, X.mulVec (b i) = 0) : X = 0 := by
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin n) (Fin n) ℂ, B = Matrix.of fun r i => b i r :=
    ⟨_, rfl⟩
  have h1 : Matrix.conjTranspose B * B = 1 := by
    ext i j
    simpa [Matrix.mul_apply, hBdef, Matrix.one_apply, Matrix.conjTranspose_apply]
      using hb i j
  have h3 : X * B = 0 := by
    ext r i
    simpa [Matrix.mul_apply, hBdef, Matrix.mulVec, dotProduct] using congrFun (hX i) r
  have hdet : IsUnit B.det := Matrix.isUnit_det_of_left_inverse h1
  have hunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hdet
  obtain ⟨u, hu⟩ := hunit
  calc X = X * (B * ↑u⁻¹) := by rw [← hu, Units.mul_inv, Matrix.mul_one]
    _ = (X * B) * ↑u⁻¹ := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h3, Matrix.zero_mul]

lemma commute_of_common_eigen {n : ℕ} (b : Fin n → Fin n → ℂ)
    (hb : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (M N : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i)
    (hN : ∀ i, ∃ μ : ℂ, N.mulVec (b i) = μ • b i) : Commute M N := by
  have h : M * N - N * M = 0 := by
    apply eq_zero_of_kills_basis b hb
    intro i
    obtain ⟨μ, hμ⟩ := hM i
    obtain ⟨ν, hν⟩ := hN i
    have e1 : (M * N).mulVec (b i) = (ν * μ) • b i := by
      rw [← Matrix.mulVec_mulVec, hν, Matrix.mulVec_smul, hμ, smul_smul]
    have e2 : (N * M).mulVec (b i) = (ν * μ) • b i := by
      rw [← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul, hν, smul_smul, mul_comm]
    rw [Matrix.sub_mulVec, e1, e2, sub_self]
  exact sub_eq_zero.mp h

lemma eigen_conj {n : ℕ} (b : Fin n → Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (σ : Equiv.Perm (Fin n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ U.mulVec (b i) = c • b (σ i))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : ∀ i, ∃ μ : ℂ, M.mulVec (b i) = μ • b i) :
    ∀ i, ∃ μ : ℂ, (star U * M * U).mulVec (b i) = μ • b i := by
  intro i
  obtain ⟨c, -, hc⟩ := hstep i
  obtain ⟨μ, hμ⟩ := hM (σ i)
  have hUU : star U * U = 1 := hU.1
  refine ⟨μ, ?_⟩
  calc (star U * M * U).mulVec (b i)
        = (star U).mulVec (M.mulVec (U.mulVec (b i))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (star U).mulVec (μ • U.mulVec (b i)) := by
          rw [hc, Matrix.mulVec_smul M c, hμ, smul_comm c μ (b (σ i))]
    _ = μ • (star U * U).mulVec (b i) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = μ • b i := by rw [hUU, Matrix.one_mulVec]

lemma heis_eigen (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (hobs : ∀ k i, ∃ μ : ℂ, (w.A k).mulVec (b i) = μ • b i) (k : Fin w.m) :
    ∀ t i, ∃ μ : ℂ, (heis w k t).mulVec (b i) = μ • b i := by
  intro t
  induction t with
  | zero =>
    intro i
    simpa [heis] using hobs k i
  | succ t ih =>
    have e : heis w k (t + 1) = star w.U * heis w k t * w.U := by
      unfold heis
      rw [pow_succ' (star w.U), pow_succ w.U]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact eigen_conj b w.U w.hU σ hstep _ ih

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, hb, σ, hstep, hobs, hreal⟩ := h
  unfold Result
  refine ⟨?_, ?_⟩
  · intro k l s t
    exact commute_of_common_eigen b hb _ _ (heis_eigen w b σ hstep hobs k s)
      (heis_eigen w b σ hstep hobs l t)
  · intro k s t
    obtain ⟨i, c, -, hst⟩ := hreal t
    obtain ⟨μ, hμ⟩ := heis_eigen w b σ hstep hobs k s i
    refine ⟨μ, ?_⟩
    rw [hst, Matrix.mulVec_smul, hμ, smul_comm]

/-- Pauli-Z, a second pointer observable complementary to `sxObs`. -/
def szObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

lemma sxObs_herm : sxObs.IsHermitian := by
  show sxObs.conjTranspose = sxObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply]

lemma szObs_herm : szObs.IsHermitian := by
  show szObs.conjTranspose = szObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [szObs, Matrix.conjTranspose_apply]

/-- An ordinary qubit world whose pointer records are Pauli-X and Pauli-Z. -/
abbrev xzWorld : World :=
  { n := 2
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
      · exact sxObs_herm
      · exact szObs_herm }

lemma heis_zero (w : World) (k : Fin w.m) : heis w k 0 = w.A k := by
  simp [heis]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨xzWorld, ?_⟩
  rintro ⟨hcomm, -⟩
  have hc := (hcomm ⟨0, by decide⟩ ⟨1, by decide⟩ 0 0).eq
  rw [heis_zero, heis_zero] at hc
  have h4 := congrFun (congrFun hc ⟨0, by decide⟩) ⟨1, by decide⟩
  simp [xzWorld, sxObs, szObs, Matrix.mul_apply, Fin.sum_univ_succ] at h4
  have h5 := congrArg Complex.re h4
  norm_num at h5
