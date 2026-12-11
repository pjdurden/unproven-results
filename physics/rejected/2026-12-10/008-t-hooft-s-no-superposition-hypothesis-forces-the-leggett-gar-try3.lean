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
/-- Heisenberg-picture pointer observable `k` at tick `t`: `(U^t)† A_k U^t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * w.A k * w.U ^ t

/-- Two-time correlator `Re ⟨ψ(0)| A_k(s) A_l(t) |ψ(0)⟩` of pointer readings. -/
def corr (w : World) (k : Fin w.m) (s : ℕ) (l : Fin w.m) (t : ℕ) : ℝ :=
  (dotProduct (star (w.ψ 0)) ((heis w k s * heis w l t).mulVec (w.ψ 0))).re

/-- Leggett–Garg inequality for all two-valued (`A² = 1`) pointer observables,
at all times. -/
def Result (w : World) : Prop :=
  ∀ (k₁ k₂ k₃ : Fin w.m) (t₁ t₂ t₃ : ℕ),
    w.A k₁ * w.A k₁ = 1 → w.A k₂ * w.A k₂ = 1 → w.A k₃ * w.A k₃ = 1 →
    corr w k₁ t₁ k₂ t₂ + corr w k₂ t₂ k₃ t₃ - corr w k₁ t₁ k₃ t₃ ≤ 1

-- @@ Proof
lemma psi_eq (w : World) (t : ℕ) : w.ψ t = (w.U ^ t).mulVec (w.ψ 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [w.hψ t, ih, Matrix.mulVec_mulVec]
    first
      | rw [pow_succ']
      | rw [pow_succ, ← (Commute.self_pow w.U t).eq]

lemma pow_unitary (w : World) (t : ℕ) : star (w.U ^ t) * w.U ^ t = 1 := by
  have h : w.U ^ t ∈ Matrix.unitaryGroup (Fin w.n) ℂ := pow_mem w.hU t
  first
    | exact unitary.star_mul_self_of_mem h
    | exact Matrix.mem_unitaryGroup_iff'.mp h

lemma psi0_dot (w : World) : dotProduct (star (w.ψ 0)) (w.ψ 0) = 1 := by
  have h : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.ofReal_pow]
    first
      | exact Complex.conj_mul' z
      | exact RCLike.conj_mul z
  simp only [dotProduct, Pi.star_apply, h]
  first
    | exact_mod_cast w.hnorm
    | rw [← Complex.ofReal_sum, w.hnorm, Complex.ofReal_one]

lemma heis_act (w : World) (hyp : Hypothesis w) (k : Fin w.m) (t : ℕ)
    (hk : w.A k * w.A k = 1) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (heis w k t).mulVec (w.ψ 0) = ε • w.ψ 0 := by
  unfold Hypothesis at hyp
  obtain ⟨b, hb, σ, -, hobs, hreal⟩ := hyp
  obtain ⟨i, c, hc, hψ⟩ := hreal t
  obtain ⟨μ, hμ⟩ := hobs k i
  have hAψ : (w.A k).mulVec (w.ψ t) = μ • w.ψ t := by
    rw [hψ, Matrix.mulVec_smul, hμ, smul_comm]
  have hne : w.ψ t ≠ 0 := by
    intro h0
    have hbi := hb i i
    rw [if_pos rfl] at hbi
    rw [hψ] at h0
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, norm_zero] at hc
      exact zero_ne_one hc
    have hb0 : b i = 0 := by
      rcases smul_eq_zero.mp h0 with h | h
      · exact absurd h hc0
      · exact h
    rw [hb0] at hbi
    simp at hbi
  have hμμ : μ * μ = 1 := by
    have h1 : (w.A k).mulVec ((w.A k).mulVec (w.ψ t)) = w.ψ t := by
      rw [Matrix.mulVec_mulVec, hk, Matrix.one_mulVec]
    rw [hAψ, Matrix.mulVec_smul, hAψ, smul_smul] at h1
    have h2 : (μ * μ - 1) • w.ψ t = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  have hε : μ = 1 ∨ μ = -1 := by
    have h3 : (μ - 1) * (μ + 1) = 0 := by linear_combination hμμ
    rcases mul_eq_zero.mp h3 with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  refine ⟨μ, hε, ?_⟩
  unfold heis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← psi_eq w t, hAψ,
    Matrix.mulVec_smul, psi_eq w t, Matrix.mulVec_mulVec, pow_unitary w t,
    Matrix.one_mulVec]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp k₁ k₂ k₃ t₁ t₂ t₃ h₁ h₂ h₃
  obtain ⟨e₁, he₁, a₁⟩ := heis_act w hyp k₁ t₁ h₁
  obtain ⟨e₂, he₂, a₂⟩ := heis_act w hyp k₂ t₂ h₂
  obtain ⟨e₃, he₃, a₃⟩ := heis_act w hyp k₃ t₃ h₃
  have key : ∀ (k l : Fin w.m) (s t : ℕ) (e f : ℂ),
      (heis w k s).mulVec (w.ψ 0) = e • w.ψ 0 →
      (heis w l t).mulVec (w.ψ 0) = f • w.ψ 0 →
      corr w k s l t = (e * f).re := by
    intro k l s t e f he hf
    unfold corr
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_smul, he, smul_smul]
    first
      | rw [dotProduct_smul, psi0_dot, smul_eq_mul, mul_one, mul_comm]
      | rw [Matrix.dotProduct_smul, psi0_dot, smul_eq_mul, mul_one, mul_comm]
  rw [key _ _ _ _ _ _ a₁ a₂, key _ _ _ _ _ _ a₂ a₃, key _ _ _ _ _ _ a₁ a₃]
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
    rcases he₃ with rfl | rfl <;> norm_num [Complex.neg_re, Complex.one_re]

/-- Real numbers viewed in `ℂ` (kept folded for computation). -/
def cr (x : ℝ) : ℂ := (x : ℂ)

lemma cr_re (x : ℝ) : (cr x).re = x := by simp [cr]
lemma cr_im (x : ℝ) : (cr x).im = 0 := by simp [cr]
lemma star_cr (x : ℝ) : star (cr x) = cr x := by
  unfold cr
  first
    | exact Complex.conj_ofReal x
    | simp
    | exact RCLike.conj_ofReal x

def pz : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![cr 1, cr 0], ![cr 0, cr (-1)]]
def pb : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![cr (4/5), cr (3/5)], ![cr (3/5), cr (-4/5)]]
def pc : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![cr (7/25), cr (24/25)], ![cr (24/25), cr (-7/25)]]
def obs3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![pz, pb, pc]
def upV : Fin 2 → ℂ := ![1, 0]

lemma pz_herm : pz.IsHermitian := by
  show pz.conjTranspose = pz
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pz, Matrix.conjTranspose_apply, star_cr]

lemma pb_herm : pb.IsHermitian := by
  show pb.conjTranspose = pb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pb, Matrix.conjTranspose_apply, star_cr]

lemma pc_herm : pc.IsHermitian := by
  show pc.conjTranspose = pc
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pc, Matrix.conjTranspose_apply, star_cr]

lemma obs3_herm (k : Fin 3) : (obs3 k).IsHermitian := by
  fin_cases k
  · exact pz_herm
  · exact pb_herm
  · exact pc_herm

lemma pz_sq : pz * pz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [pz, cr_re, cr_im, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma pb_sq : pb * pb = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [pb, cr_re, cr_im, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma pc_sq : pc * pc = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [pc, cr_re, cr_im, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

@[reducible] def wLG : World :=
  { n := 2
    U := 1
    hU := one_mem _
    ψ := fun _ => upV
    hψ := fun t => by simp
    hnorm := by simp [upV, Fin.sum_univ_two]
    m := 3
    A := obs3
    hA := obs3_herm }

lemma corr_lg (k l : Fin 3) (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (hk : obs3 k = M) (hl : obs3 l = N) :
    corr wLG k 0 l 0 = (dotProduct (star upV) ((M * N).mulVec upV)).re := by
  subst hk
  subst hl
  unfold corr heis
  simp only [pow_zero, star_one, mul_one, one_mul] <;> rfl

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wLG, fun h => ?_⟩
  have hlg := h (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) 0 0 0 pz_sq pb_sq pc_sq
  rw [corr_lg 0 1 pz pb rfl rfl, corr_lg 1 2 pb pc rfl rfl,
    corr_lg 0 2 pz pc rfl rfl] at hlg
  norm_num [pz, pb, pc, upV, cr_re, cr_im, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, Pi.star_apply] at hlg <;>
    linarith
