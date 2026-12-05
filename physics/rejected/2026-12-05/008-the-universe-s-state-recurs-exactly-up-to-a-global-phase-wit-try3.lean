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
/-- The actual state of the universe recurs exactly, up to a global phase, with a
period `p` between `1` and the Hilbert-space dimension `n`. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t

-- @@ Proof
lemma shift (w : World) : ∀ s t : ℕ, w.ψ (s + t) = (w.U ^ s).mulVec (w.ψ t) := by
  intro s t
  induction s with
  | zero => simp
  | succ s ih =>
    have e : s + 1 + t = (s + t) + 1 := by omega
    rw [e, w.hψ, ih, Matrix.mulVec_mulVec, pow_succ']

lemma cancel_unitary (w : World) (s : ℕ) (x y : Fin w.n → ℂ)
    (h : (w.U ^ s).mulVec x = (w.U ^ s).mulVec y) : x = y := by
  have hV : w.U ^ s ∈ Matrix.unitaryGroup (Fin w.n) ℂ := pow_mem w.hU s
  have h1 : star (w.U ^ s) * w.U ^ s = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have h2 := congrArg (fun v => (star (w.U ^ s)).mulVec v) h
  simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at h2
  exact h2

lemma recur (w : World) (s p : ℕ) (c : ℂ) (h : w.ψ (s + p) = c • w.ψ s) :
    ∀ t, w.ψ (t + p) = c • w.ψ t := by
  have h0 : w.ψ p = c • w.ψ 0 := by
    apply cancel_unitary w s
    rw [Matrix.mulVec_smul, ← shift w s p, ← shift w s 0, add_zero]
    exact h
  intro t
  rw [shift w t p, h0, Matrix.mulVec_smul, ← shift w t 0, add_zero]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, -, _, -, -, hreal⟩ := h
  choose idx c hc hψ' using hreal
  have hne : ∀ t, c t ≠ 0 := by
    intro t h0
    have := hc t
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have key : ∀ a d : ℕ, a < d → d ≤ w.n → idx a = idx d → Result w := by
    intro a d had hdn hid
    refine ⟨d - a, by omega, by omega, c d / c a, ?_, ?_⟩
    · rw [norm_div, hc, hc, div_one]
    · apply recur w a (d - a)
      have e : a + (d - a) = d := by omega
      rw [e, hψ' d, hψ' a, smul_smul, div_mul_cancel₀ (c d) (hne a), hid]
  obtain ⟨x, y, hxy, hf⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (w.n + 1) => idx j.val) (by simp)
  have hv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx := x.isLt
  have hy := y.isLt
  rcases lt_or_gt_of_ne hv with h | h
  · exact key x.val y.val h (by omega) hf
  · exact key y.val x.val h (by omega) hf.symm

/-- A diagonal phase unitary of order 4. -/
def Ud : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, Complex.I]]

def v0 : Fin 2 → ℂ := ![3/5, 4/5]

lemma Ud_unitary : Ud ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ud, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.conj_I]

def wd : World where
  n := 2
  U := Ud
  hU := Ud_unitary
  ψ := fun t => (Ud ^ t).mulVec v0
  hψ := fun t => by
    show (Ud ^ (t + 1)).mulVec v0 = Ud.mulVec ((Ud ^ t).mulVec v0)
    rw [pow_succ', ← Matrix.mulVec_mulVec]
  hnorm := by
    show ∑ i, ‖(Ud ^ 0).mulVec v0 i‖ ^ 2 = 1
    simp [v0, Fin.sum_univ_two]
    norm_num
  m := 0
  A := fun k => k.elim0
  hA := fun k => k.elim0

lemma psi0 : wd.ψ 0 = v0 := by
  show (Ud ^ 0).mulVec v0 = v0
  simp

lemma psi1 : wd.ψ 1 = ![3/5, 4/5 * Complex.I] := by
  show (Ud ^ 1).mulVec v0 = _
  rw [pow_one]
  ext i
  fin_cases i <;> simp [Ud, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

lemma psi2 : wd.ψ 2 = ![3/5, -(4/5)] := by
  have h21 : wd.ψ 2 = Ud.mulVec (wd.ψ 1) := wd.hψ 1
  rw [h21, psi1]
  ext i
  fin_cases i <;> simp [Ud, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination (4/5 : ℂ) * Complex.I_sq

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wd, ?_⟩
  rintro ⟨p, hp0, hpn, c, -, h⟩
  have hpn' : p ≤ 2 := hpn
  have h0 := h 0
  rw [zero_add, psi0] at h0
  rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
  · rw [psi1] at h0
    have h0' : (![3/5, 4/5 * Complex.I] : Fin 2 → ℂ) = c • v0 := h0
    have ha : (3/5 : ℂ) = c * (3/5) := by
      have := congrFun h0' 0
      simp only [Pi.smul_apply, smul_eq_mul, v0] at this
      simpa using this
    have hb : (4/5 : ℂ) * Complex.I = c * (4/5) := by
      have := congrFun h0' 1
      simp only [Pi.smul_apply, smul_eq_mul, v0] at this
      simpa using this
    have hc1 : c = 1 := by linear_combination (-(5:ℂ)/3) * ha
    have hI : Complex.I = 1 := by linear_combination (5/4 : ℂ) * hb + hc1
    have := congrArg Complex.im hI
    simp at this
  · rw [psi2] at h0
    have h0' : (![3/5, -(4/5)] : Fin 2 → ℂ) = c • v0 := h0
    have ha : (3/5 : ℂ) = c * (3/5) := by
      have := congrFun h0' 0
      simp only [Pi.smul_apply, smul_eq_mul, v0] at this
      simpa using this
    have hb : -(4/5 : ℂ) = c * (4/5) := by
      have := congrFun h0' 1
      simp only [Pi.smul_apply, smul_eq_mul, v0] at this
      simpa using this
    have hc1 : c = 1 := by linear_combination (-(5:ℂ)/3) * ha
    have h8 : (8/5 : ℂ) = 0 := by linear_combination (-1 : ℂ) * hb + (-(4:ℂ)/5) * hc1
    norm_num at h8
