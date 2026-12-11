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
/-- Exact recurrence of the universe: there is a period `p` with `1 ≤ p ≤ n`
(`n` the Hilbert-space dimension) such that at every time the state after `p` more
ticks equals the present state up to a global phase. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧
    ∀ t : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ (t + p) = c • w.ψ t

-- @@ Proof
lemma ontic_orbit (w : World) (b : Fin w.n → Fin w.n → ℂ) (σ : Equiv.Perm (Fin w.n))
    (hstep : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ w.U.mulVec (b i) = c • b (σ i))
    (t : ℕ) (i : Fin w.n) (c : ℂ) (hc : ‖c‖ = 1) (ht : w.ψ t = c • b i) :
    ∀ k : ℕ, ∃ d : ℂ, ‖d‖ = 1 ∧ w.ψ (t + k) = d • b ((σ ^ k) i) := by
  intro k
  induction k with
  | zero =>
    exact ⟨c, hc, by rw [Nat.add_zero, pow_zero, Equiv.Perm.one_apply]; exact ht⟩
  | succ k ih =>
    obtain ⟨d, hd, hk⟩ := ih
    obtain ⟨e, he, hU⟩ := hstep ((σ ^ k) i)
    refine ⟨d * e, by rw [norm_mul, hd, he, one_mul], ?_⟩
    rw [← add_assoc, w.hψ, hk, Matrix.mulVec_smul, hU, smul_smul, pow_succ',
      Equiv.Perm.mul_apply]

lemma perm_return_aux {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (h : (σ ^ a) i = (σ ^ b) i) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n ∧ (σ ^ p) i = i := by
  refine ⟨b - a, by omega, by omega, ?_⟩
  have h2 : (σ ^ a) ((σ ^ (b - a)) i) = (σ ^ a) i := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, h]
  exact (σ ^ a).injective h2

lemma perm_return {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n ∧ (σ ^ p) i = i := by
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (n + 1) => (σ ^ (a : ℕ)) i) (by simp)
  have hv : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hv with h | h
  · exact perm_return_aux σ i x y h (Nat.le_of_lt_succ y.isLt) hf
  · exact perm_return_aux σ i y x h (Nat.le_of_lt_succ x.isLt) hf.symm

lemma phase_ratio {n : ℕ} {u v x : Fin n → ℂ} {d1 d2 : ℂ}
    (h2 : u = d2 • x) (h1 : v = d1 • x) (hd2 : ‖d2‖ = 1) (hd1 : ‖d1‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ u = c • v := by
  have h0 : d1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hd1
    exact zero_ne_one hd1
  refine ⟨d2 / d1, by rw [norm_div, hd1, hd2, div_one], ?_⟩
  rw [h2, h1, smul_smul, div_mul_eq_mul_div, mul_div_assoc, div_self h0, mul_one]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, -, σ, hstep, -, hreal⟩ := h
  obtain ⟨i, c, hc, h0⟩ := hreal 0
  obtain ⟨p, hp1, hpn, hp⟩ := perm_return σ i
  refine ⟨p, hp1, hpn, fun t => ?_⟩
  obtain ⟨d1, hd1, h1⟩ := ontic_orbit w b σ hstep 0 i c hc h0 t
  obtain ⟨d2, hd2, h2⟩ := ontic_orbit w b σ hstep 0 i c hc h0 (t + p)
  rw [zero_add] at h1 h2
  rw [pow_add, Equiv.Perm.mul_apply, hp] at h2
  exact phase_ratio h2 h1 hd2 hd1

/-- A real rotation with cos = 3/5, sin = 4/5. -/
def rotU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3/5, -4/5], ![4/5, 3/5]]

def e0 : Fin 2 → ℂ := ![1, 0]

lemma star35 : star ((3 : ℂ) / 5) = 3 / 5 := by
  first
  | (simp; done)
  | (show (starRingEnd ℂ) ((3 : ℂ) / 5) = 3 / 5; simp)
  | (rw [Complex.star_def]; simp)

lemma star45 : star ((4 : ℂ) / 5) = 4 / 5 := by
  first
  | (simp; done)
  | (show (starRingEnd ℂ) ((4 : ℂ) / 5) = 4 / 5; simp)
  | (rw [Complex.star_def]; simp)

lemma starm45 : star ((-4 : ℂ) / 5) = -4 / 5 := by
  first
  | (simp; done)
  | (show (starRingEnd ℂ) ((-4 : ℂ) / 5) = -4 / 5; simp)
  | (rw [Complex.star_def]; simp)

lemma rotU_unitary : rotU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply,
      star35, star45, starm45, map_div₀, map_neg, map_ofNat] <;>
    norm_num

lemma psi1 : (rotU ^ 1).mulVec e0 1 = 4 / 5 := by
  rw [pow_one]
  simp [rotU, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

lemma psi2 : (rotU ^ 2).mulVec e0 1 = 24 / 25 := by
  rw [pow_two, ← Matrix.mulVec_mulVec]
  simp [rotU, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := rotU
            hU := rotU_unitary
            ψ := fun t => (rotU ^ t).mulVec e0
            hψ := fun t => by
              show (rotU ^ (t + 1)).mulVec e0 = rotU.mulVec ((rotU ^ t).mulVec e0)
              rw [pow_succ', Matrix.mulVec_mulVec]
            hnorm := by simp [e0, Fin.sum_univ_two]
            m := 0
            A := fun k => k.elim0
            hA := fun k => k.elim0 }, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨p, hp1, hp2, hall⟩ := h
  have hp2' : p ≤ 2 := hp2
  obtain ⟨c, -, hc⟩ := hall 0
  have hc' : (rotU ^ (0 + p)).mulVec e0 = c • (rotU ^ 0).mulVec e0 := hc
  rw [zero_add, pow_zero, Matrix.one_mulVec] at hc'
  have h1 := congrFun hc' 1
  obtain rfl | rfl : p = 1 ∨ p = 2 := by omega
  · rw [psi1] at h1
    norm_num [e0] at h1
  · rw [psi2] at h1
    norm_num [e0] at h1
