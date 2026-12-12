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
/-- Survival amplitude `⟨ψ(0), ψ(t)⟩`. -/
def overlap (w : World) (t : ℕ) : ℂ := ∑ k, star (w.ψ 0 k) * w.ψ t k

def Result (w : World) : Prop :=
  (∀ t : ℕ, overlap w t = 0 ∨ ∃ d : ℂ, ‖d‖ = 1 ∧ w.ψ t = d • w.ψ 0) ∧
  (∃ p : ℕ, 0 < p ∧ ∃ d : ℂ, ‖d‖ = 1 ∧ w.ψ p = d • w.ψ 0)

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, hb, σ, hstep, -, hreal⟩ := h
  obtain ⟨i0, c0, hc0, h0⟩ := hreal 0
  have hc0ne : c0 ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hc0
    exact zero_ne_one hc0
  have key : ∀ s : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ s = c • b ((σ ^ s) i0) := by
    intro s
    induction s with
    | zero =>
      refine ⟨c0, hc0, ?_⟩
      rw [pow_zero, Equiv.Perm.one_apply]
      exact h0
    | succ s ih =>
      obtain ⟨c, hc, hs⟩ := ih
      obtain ⟨d, hd, hU⟩ := hstep ((σ ^ s) i0)
      refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
      rw [w.hψ s, hs, Matrix.mulVec_smul, hU, smul_smul, pow_succ', Equiv.Perm.mul_apply]
  have revive : ∀ (s : ℕ) (c : ℂ), w.ψ s = c • b i0 → ‖c‖ = 1 →
      ∃ d : ℂ, ‖d‖ = 1 ∧ w.ψ s = d • w.ψ 0 := by
    intro s c hs hc
    refine ⟨c * c0⁻¹, by rw [norm_mul, norm_inv, hc, hc0, inv_one, one_mul], ?_⟩
    rw [hs, h0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0ne, mul_one]
  refine ⟨?_, ?_⟩
  · intro t
    obtain ⟨c, hc, ht⟩ := key t
    by_cases hj : (σ ^ t) i0 = i0
    · right
      rw [hj] at ht
      exact revive t c ht hc
    · left
      have hsum := hb i0 ((σ ^ t) i0)
      rw [if_neg (fun h => hj h.symm)] at hsum
      unfold overlap
      rw [ht, h0]
      calc ∑ k, star ((c0 • b i0) k) * (c • b ((σ ^ t) i0)) k
          = star c0 * c * ∑ k, star (b i0 k) * b ((σ ^ t) i0) k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            simp only [Pi.smul_apply, smul_eq_mul, star_mul']
            ring
        _ = 0 := by rw [hsum, mul_zero]
  · refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    obtain ⟨c, hc, hp⟩ := key (orderOf σ)
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hp
    exact revive _ c hp hc

def r3 : ℂ := ((3 / 5 : ℝ) : ℂ)
def r4 : ℂ := ((4 / 5 : ℝ) : ℂ)

lemma conj_r3 : (starRingEnd ℂ) r3 = r3 := by
  unfold r3
  exact Complex.conj_ofReal _

lemma conj_r4 : (starRingEnd ℂ) r4 = r4 := by
  unfold r4
  exact Complex.conj_ofReal _

lemma r_id : r3 * r3 + r4 * r4 = 1 := by
  unfold r3 r4
  push_cast
  norm_num

lemma r3_ne : r3 ≠ 0 := by
  unfold r3
  exact Complex.ofReal_ne_zero.mpr (by norm_num)

lemma r4_ne : r4 ≠ 0 := by
  unfold r4
  exact Complex.ofReal_ne_zero.mpr (by norm_num)

/-- A real rotation by the angle with cosine 3/5. It mixes basis states. -/
def rotU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![r3, -r4], ![r4, r3]]

lemma rotU_mem : rotU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, conj_r3, conj_r4] <;>
    first
      | linear_combination r_id
      | ring

def rotWorld : World :=
  { n := 2
    U := rotU
    hU := rotU_mem
    ψ := fun t => (rotU ^ t).mulVec upState
    hψ := fun t => by
      show (rotU ^ (t + 1)).mulVec upState = rotU.mulVec ((rotU ^ t).mulVec upState)
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    hnorm := by
      show ∑ i, ‖((rotU ^ 0).mulVec upState) i‖ ^ 2 = 1
      simp [upState, Fin.sum_univ_two]
    m := 0
    A := fun k => k.elim0
    hA := fun k => k.elim0 }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨rotWorld, ?_⟩
  rintro ⟨h1, -⟩
  have hψ0 : rotWorld.ψ 0 = upState := by
    show (rotU ^ 0).mulVec upState = upState
    simp
  have hψ1 : rotWorld.ψ 1 = ![r3, r4] := by
    show (rotU ^ 1).mulVec upState = ![r3, r4]
    ext i
    fin_cases i <;> simp [rotU, upState, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases h1 1 with h | ⟨c, -, hc⟩
  · have hov : overlap rotWorld 1 = r3 := by
      show ∑ k : Fin 2, star (rotWorld.ψ 0 k) * rotWorld.ψ 1 k = r3
      rw [hψ0, hψ1, Fin.sum_univ_two]
      simp [upState]
    rw [hov] at h
    exact r3_ne h
  · have ha : rotWorld.ψ 1 (1 : Fin 2) = r4 := by
      rw [hψ1]
      simp
    have hb0 : rotWorld.ψ 0 (1 : Fin 2) = 0 := by
      rw [hψ0]
      simp [upState]
    have h2 : rotWorld.ψ 1 (1 : Fin 2) = c * rotWorld.ψ 0 (1 : Fin 2) :=
      congrFun hc (1 : Fin 2)
    rw [ha, hb0, mul_zero] at h2
    exact r4_ne h2
