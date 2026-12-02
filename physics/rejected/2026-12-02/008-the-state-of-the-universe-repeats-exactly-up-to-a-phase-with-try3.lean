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
/-- The actual state of the universe is exactly periodic up to a global phase,
with a period `p` between `1` and the Hilbert-space dimension `n`. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ k : ℂ, ‖k‖ = 1 ∧ ∀ t : ℕ, w.ψ (p + t) = k • w.ψ t

-- @@ Proof
lemma psi_add (w : World) (s t : ℕ) : w.ψ (s + t) = (w.U ^ t).mulVec (w.ψ s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, w.hψ, ih, Matrix.mulVec_mulVec, pow_succ']

lemma cancel_pow (w : World) (a : ℕ) (x y : Fin w.n → ℂ)
    (h : (w.U ^ a).mulVec x = (w.U ^ a).mulVec y) : x = y := by
  have hUa : star (w.U ^ a) * w.U ^ a = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (pow_mem w.hU a)
  have h2 := congrArg (fun v => (star (w.U ^ a)).mulVec v) h
  simp only [Matrix.mulVec_mulVec, hUa, Matrix.one_mulVec] at h2
  exact h2

lemma recur_shift (w : World) (a e : ℕ) (hae : a < e) (k : ℂ)
    (h : w.ψ e = k • w.ψ a) : w.ψ (e - a) = k • w.ψ 0 := by
  have e1 : w.ψ e = (w.U ^ a).mulVec (w.ψ (e - a)) := by
    rw [← psi_add w (e - a) a, Nat.sub_add_cancel hae.le]
  have e2 : w.ψ a = (w.U ^ a).mulVec (w.ψ 0) := by
    rw [← psi_add w 0 a, zero_add]
  apply cancel_pow w a
  rw [Matrix.mulVec_smul, ← e1, ← e2]
  exact h

lemma ne_zero_of_norm_one {c : ℂ} (hc : ‖c‖ = 1) : c ≠ 0 := by
  intro h
  rw [h, norm_zero] at hc
  exact zero_ne_one hc

lemma recur (w : World) (hw : Hypothesis w) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ k : ℂ, ‖k‖ = 1 ∧ w.ψ p = k • w.ψ 0 := by
  unfold Hypothesis at hw
  obtain ⟨b, -, σ, -, -, hreal⟩ := hw
  choose i c hc hψ using hreal
  have key : ∀ a e : ℕ, a < e → e ≤ w.n → i a = i e →
      ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ k : ℂ, ‖k‖ = 1 ∧ w.ψ p = k • w.ψ 0 := by
    intro a e hae hen hi
    refine ⟨e - a, by omega, by omega, c e * (c a)⁻¹, ?_, ?_⟩
    · simp [norm_inv, hc]
    · apply recur_shift w a e hae
      rw [hψ e, hψ a, hi, smul_smul, mul_assoc,
        inv_mul_cancel₀ (ne_zero_of_norm_one (hc a)), mul_one]
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (w.n + 1) => i (t : ℕ)) (by simp)
  have hne : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Fin.ext h)
  have hx := x.isLt
  have hy := y.isLt
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key x y h (by omega) hfxy
  · exact key y x h (by omega) hfxy.symm

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨p, hp1, hpn, k, hk, hp⟩ := recur w hw
  unfold Result
  refine ⟨p, hp1, hpn, k, hk, fun t => ?_⟩
  rw [psi_add w p t, hp, Matrix.mulVec_smul, ← psi_add w 0 t, zero_add]

/-- Rotation by the angle with cosine 3/5 and sine 4/5. -/
def rot : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3/5, -4/5], ![4/5, 3/5]]

def e0 : Fin 2 → ℂ := ![1, 0]

lemma rot_unitary : rot ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      map_div₀, map_neg, map_ofNat] <;>
    norm_num

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := rot
            hU := rot_unitary
            ψ := fun t => (rot ^ t).mulVec e0
            hψ := fun t => by
              show (rot ^ (t + 1)).mulVec e0 = rot.mulVec ((rot ^ t).mulVec e0)
              rw [Matrix.mulVec_mulVec, pow_succ']
            hnorm := by simp [e0, Fin.sum_univ_two]
            m := 0
            A := fun k => k.elim0
            hA := fun k => k.elim0 }, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨p, hp1, hpn, k, hk, hp⟩ := h
  have hpn' : p ≤ 2 := hpn
  have hp' : ∀ t, (rot ^ (p + t)).mulVec e0 = k • (rot ^ t).mulVec e0 := hp
  have h0 := hp' 0
  simp only [add_zero, pow_zero, Matrix.one_mulVec] at h0
  interval_cases p
  · have h1 := congrFun h0 1
    simp [rot, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  · rw [pow_two, ← Matrix.mulVec_mulVec] at h0
    have h1 := congrFun h0 1
    simp [rot, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
