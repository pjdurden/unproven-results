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
/-- Heisenberg two-time correlation of pointer observables in the actual state:
`⟨ψ(s+d) | A_k U^d A_l | ψ(s)⟩ = ⟨ψ(0) | A_k(s+d) A_l(s) | ψ(0)⟩`. -/
def corr (w : World) (k l : Fin w.m) (s d : ℕ) : ℂ :=
  ∑ j, star (w.ψ (s + d) j) *
    ((w.A k).mulVec ((w.U ^ d).mulVec ((w.A l).mulVec (w.ψ s))) j)

/-- All two-time pointer correlation functions are real, so the Kubo
response `i⟨[A_k(s+d), A_l(s)]⟩ = -2 Im corr` vanishes. -/
def Result (w : World) : Prop :=
  ∀ (k l : Fin w.m) (s d : ℕ), (corr w k l s d).im = 0

-- @@ Proof
theorem evolve (w : World) (s d : ℕ) : (w.U ^ d).mulVec (w.ψ s) = w.ψ (s + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, ← Nat.add_assoc]
    exact (w.hψ (s + d)).symm

theorem herm_im {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (v : Fin n → ℂ) : (∑ i, star (v i) * (A.mulVec v) i).im = 0 := by
  have hA' : ∀ i j, star (A i j) = A j i := by
    intro i j
    have h := congrFun (congrFun hA j) i
    rw [Matrix.conjTranspose_apply] at h
    exact h
  have key : ∀ i j, (star (v j) * (A j i * v i)).im
      = -(star (v i) * (A i j * v j)).im := by
    intro i j
    rw [← hA' i j]
    first
      | (simp only [← starRingEnd_apply, Complex.mul_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]; ring)
      | (simp [Complex.mul_im, Complex.mul_re]; ring)
  have hsum : (∑ i, star (v i) * (A.mulVec v) i).im
      = ∑ i, ∑ j, (star (v i) * (A i j * v j)).im := by
    first
      | simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.im_sum]
      | simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.im_sum]
  rw [hsum]
  have hX : (∑ i, ∑ j, (star (v i) * (A i j * v j)).im)
      = -(∑ i, ∑ j, (star (v i) * (A i j * v j)).im) := by
    calc (∑ i, ∑ j, (star (v i) * (A i j * v j)).im)
        = ∑ j, ∑ i, (star (v i) * (A i j * v j)).im := Finset.sum_comm
      _ = ∑ j, ∑ i, -(star (v j) * (A j i * v i)).im := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
          exact key j i
      _ = -(∑ j, ∑ i, (star (v j) * (A j i * v i)).im) := by
          simp only [Finset.sum_neg_distrib]
  linarith

theorem eig (w : World) (h : Hypothesis w) (k : Fin w.m) (t : ℕ) :
    ∃ μ : ℂ, μ.im = 0 ∧ (w.A k).mulVec (w.ψ t) = μ • w.ψ t ∧
      (∑ j, star (w.ψ t j) * w.ψ t j).im = 0 := by
  obtain ⟨b, horth, σ, -, hobs, hreal⟩ := h
  obtain ⟨i, c, hc, hψt⟩ := hreal t
  obtain ⟨μ, hμ⟩ := hobs k i
  have hAv : (w.A k).mulVec (w.ψ t) = μ • w.ψ t := by
    rw [hψt, Matrix.mulVec_smul, hμ, smul_comm]
  have hbb : ∑ j, star (b i j) * b i j = 1 := by
    have := horth i i
    rw [if_pos rfl] at this
    exact this
  have hN : (∑ j, star (w.ψ t j) * w.ψ t j) = star c * c := by
    rw [hψt]
    rw [show star c * c = star c * c * ∑ j, star (b i j) * b i j by rw [hbb, mul_one],
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul]; ring)
  have hNim : (star c * c).im = 0 := by
    first
      | (simp only [← starRingEnd_apply, Complex.mul_im, Complex.conj_re,
          Complex.conj_im]; ring)
      | simp [Complex.mul_im, mul_comm]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    exact zero_ne_one hc
  have hNne : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc0) hc0
  have hq := herm_im (w.A k) (w.hA k) (w.ψ t)
  rw [hAv] at hq
  have hsm : (∑ j, star (w.ψ t j) * (μ • w.ψ t) j) = μ * (star c * c) := by
    rw [← hN, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
  rw [hsm, Complex.mul_im, hNim, mul_zero, zero_add] at hq
  have hNre : (star c * c).re ≠ 0 := by
    intro hr
    exact hNne (Complex.ext (by rw [hr, Complex.zero_re]) (by rw [hNim, Complex.zero_im]))
  have hμr : μ.im = 0 := (mul_eq_zero.mp hq).resolve_right hNre
  exact ⟨μ, hμr, hAv, by rw [hN]; exact hNim⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h k l s d
  obtain ⟨μ, hμr, hAl, -⟩ := eig w h l s
  obtain ⟨ν, hνr, hAk, hN⟩ := eig w h k (s + d)
  unfold corr
  rw [hAl, Matrix.mulVec_smul, evolve, Matrix.mulVec_smul, hAk]
  rw [show (∑ j, star (w.ψ (s + d) j) * (μ • ν • w.ψ (s + d)) j)
      = μ * ν * ∑ j, star (w.ψ (s + d) j) * w.ψ (s + d) j by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)]
  rw [Complex.mul_im, hN, mul_zero, zero_add, Complex.mul_im, hμr, hνr]
  simp

/-- Pauli-Y, a second pointer observable. -/
def syObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

theorem sxObs_herm : sxObs.IsHermitian := by
  show sxObs.conjTranspose = sxObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sxObs, Matrix.conjTranspose_apply]

theorem syObs_herm : syObs.IsHermitian := by
  have hI : star Complex.I = -Complex.I := by
    first
      | exact Complex.conj_I
      | simp [Complex.ext_iff]
  show syObs.conjTranspose = syObs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [syObs, Matrix.conjTranspose_apply, hI]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := 1
            hU := one_mem _
            ψ := fun _ => upState
            hψ := fun t => by simp
            hnorm := by simp [upState, Fin.sum_univ_two]
            m := 2
            A := ![sxObs, syObs]
            hA := fun k => by
              fin_cases k
              · exact sxObs_herm
              · exact syObs_herm }, ?_⟩
  intro h
  have h1 := h (0 : Fin 2) (1 : Fin 2) 0 0
  simp [corr, sxObs, syObs, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
