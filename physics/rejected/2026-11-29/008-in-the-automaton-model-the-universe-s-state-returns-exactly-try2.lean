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
/-- Exact recurrence: for some period `p` with `1 ≤ p ≤ n` Planck ticks and one fixed
unit phase `c`, the actual state of the universe satisfies `ψ (t + p) = c • ψ t` at every
tick `t`. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t : ℕ, w.ψ (t + p) = c • w.ψ t

-- @@ Proof
lemma U_cancel (w : World) {v u : Fin w.n → ℂ} (h : w.U.mulVec v = w.U.mulVec u) :
    v = u := by
  have hU : star w.U * w.U = 1 := by
    first
    | exact w.hU.1
    | exact Matrix.mem_unitaryGroup_iff'.mp w.hU
    | exact unitary.star_mul_self_of_mem w.hU
    | exact Unitary.star_mul_self_of_mem w.hU
  calc v = (star w.U * w.U).mulVec v := by rw [hU, Matrix.one_mulVec]
    _ = (star w.U).mulVec (w.U.mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = (star w.U).mulVec (w.U.mulVec u) := by rw [h]
    _ = (star w.U * w.U).mulVec u := by rw [Matrix.mulVec_mulVec]
    _ = u := by rw [hU, Matrix.one_mulVec]

lemma shift_forward (w : World) {p : ℕ} {c : ℂ} (h : w.ψ p = c • w.ψ 0) :
    ∀ t : ℕ, w.ψ (t + p) = c • w.ψ t := by
  intro t
  induction t with
  | zero => rw [Nat.zero_add]; exact h
  | succ t ih =>
    rw [show t + 1 + p = (t + p) + 1 by omega, w.hψ (t + p), w.hψ t, ih,
      Matrix.mulVec_smul]

lemma shift_back (w : World) {p : ℕ} {c : ℂ} :
    ∀ a : ℕ, w.ψ (a + p) = c • w.ψ a → w.ψ p = c • w.ψ 0 := by
  intro a
  induction a with
  | zero => intro h; rw [Nat.zero_add] at h; exact h
  | succ a ih =>
    intro h
    apply ih
    apply U_cancel w
    rw [Matrix.mulVec_smul, ← w.hψ, ← w.hψ, show a + p + 1 = a + 1 + p by omega]
    exact h

lemma collide (w : World) {v : Fin w.n → ℂ} {a d : ℕ} {c₁ c₂ : ℂ}
    (h₁ : ‖c₁‖ = 1) (h₂ : ‖c₂‖ = 1) (ha : w.ψ a = c₁ • v) (hb : w.ψ (a + d) = c₂ • v) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t : ℕ, w.ψ (t + d) = c • w.ψ t := by
  have hc₁ : c₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h₁
    exact zero_ne_one h₁
  have hv : v = c₁⁻¹ • w.ψ a := by
    rw [ha, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
  have key : w.ψ (a + d) = (c₂ * c₁⁻¹) • w.ψ a := by
    rw [hb, hv, smul_smul]
  refine ⟨c₂ * c₁⁻¹, ?_, shift_forward w (shift_back w a key)⟩
  rw [norm_mul, norm_inv, h₁, h₂]
  norm_num

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, -, -, -, -, hreal⟩ := h
  choose idx ph hph hst using hreal
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (w.n + 1) => idx t.val) (by simp)
  have hidx : idx x.val = idx y.val := hfxy
  have hne : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  have hx := x.isLt
  have hy := y.isLt
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨y.val - x.val, by omega, by omega, ?_⟩
    exact collide w (hph x.val) (hph y.val) (hst x.val)
      (by rw [show x.val + (y.val - x.val) = y.val by omega, hst y.val, hidx])
  · refine ⟨x.val - y.val, by omega, by omega, ?_⟩
    exact collide w (hph y.val) (hph x.val) (hst y.val)
      (by rw [show y.val + (x.val - y.val) = x.val by omega, hst x.val, hidx])

/-- One-qubit tick: phase `1` on the first basis state and `i` on the second. -/
def U2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]

/-- The superposed state `(3/5, iᵗ · 4/5)` at tick `t`. -/
def psi2 (t : ℕ) : Fin 2 → ℂ := ![((3/5 : ℝ) : ℂ), Complex.I ^ t * ((4/5 : ℝ) : ℂ)]

lemma U2_star_mul : star U2 * U2 = 1 := by
  first
  | (unfold U2
     rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
       Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
     congr 1
     funext i
     fin_cases i
     · first
       | (simp; done)
       | (show star (1 : ℂ) * 1 = 1; simp)
     · first
       | (show (starRingEnd ℂ) Complex.I * Complex.I = 1
          rw [Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg])
       | (simp; done)
       | (simp [Complex.ext_iff]))
  | (ext i j
     fin_cases i <;> fin_cases j <;>
       simp [U2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
         Matrix.diagonal_apply, Complex.ext_iff])

lemma U2_mul_star : U2 * star U2 = 1 := by
  first
  | (unfold U2
     rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
       Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
     congr 1
     funext i
     fin_cases i
     · first
       | (simp; done)
       | (show (1 : ℂ) * star (1 : ℂ) = 1; simp)
     · first
       | (show Complex.I * (starRingEnd ℂ) Complex.I = 1
          rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg])
       | (simp; done)
       | (simp [Complex.ext_iff]))
  | (ext i j
     fin_cases i <;> fin_cases j <;>
       simp [U2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
         Matrix.diagonal_apply, Complex.ext_iff])

/-- A qubit whose tick is a phase-permutation of the standard basis (identity permutation,
phases `1` and `i`) with no pointer observables, but whose actual state is a superposition. -/
def w2 : World where
  n := 2
  U := U2
  hU := by
    first
    | exact ⟨U2_star_mul, U2_mul_star⟩
    | exact Matrix.mem_unitaryGroup_iff.mpr U2_mul_star
    | exact unitary.mem_iff.mpr ⟨U2_star_mul, U2_mul_star⟩
    | exact Unitary.mem_iff.mpr ⟨U2_star_mul, U2_mul_star⟩
  ψ := psi2
  hψ := fun t => by
    funext i
    fin_cases i
    · unfold U2
      rw [Matrix.mulVec_diagonal]
      show ((3/5 : ℝ) : ℂ) = 1 * ((3/5 : ℝ) : ℂ)
      rw [one_mul]
    · unfold U2
      rw [Matrix.mulVec_diagonal]
      show Complex.I ^ (t + 1) * ((4/5 : ℝ) : ℂ)
        = Complex.I * (Complex.I ^ t * ((4/5 : ℝ) : ℂ))
      ring
  hnorm := by
    rw [Fin.sum_univ_two]
    show ‖((3/5 : ℝ) : ℂ)‖ ^ 2 + ‖Complex.I ^ 0 * ((4/5 : ℝ) : ℂ)‖ ^ 2 = 1
    first
    | (rw [pow_zero, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
       norm_num
       done)
    | (simp only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
       norm_num
       done)
    | (simp [Complex.sq_norm, Complex.normSq_apply]
       norm_num)
  m := 0
  A := fun k => k.elim0
  hA := fun k => k.elim0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, ?_⟩
  rintro ⟨p, hp0, hpn, c, -, hper⟩
  change p ≤ 2 at hpn
  change ∀ t : ℕ, psi2 (t + p) = c • psi2 t at hper
  have e0 := congrFun (hper 0) 0
  have e1 := congrFun (hper 0) 1
  change ((3/5 : ℝ) : ℂ) = c * ((3/5 : ℝ) : ℂ) at e0
  change Complex.I ^ (0 + p) * ((4/5 : ℝ) : ℂ)
    = c * (Complex.I ^ 0 * ((4/5 : ℝ) : ℂ)) at e1
  have h35 : ((3/5 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; norm_num
  have h45 : ((4/5 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; norm_num
  have hc : c = 1 := mul_right_cancel₀ h35 (e0.symm.trans (one_mul _).symm)
  rw [hc, Nat.zero_add, pow_zero, one_mul, one_mul] at e1
  have hIp : Complex.I ^ p = 1 := mul_right_cancel₀ h45 (e1.trans (one_mul _).symm)
  interval_cases p
  · rw [pow_one] at hIp
    have := congrArg Complex.im hIp
    simp at this
  · rw [pow_two, Complex.I_mul_I] at hIp
    have := congrArg Complex.re hIp
    norm_num at this
