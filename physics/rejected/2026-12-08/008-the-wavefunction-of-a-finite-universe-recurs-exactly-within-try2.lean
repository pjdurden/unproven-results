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
/-- Exact recurrence: the actual state returns to itself, up to one fixed global phase,
after some period `T` with `1 ≤ T ≤ n`, and is periodic with that period forever. -/
def Result (w : World) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ T ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t : ℕ, w.ψ (t + T) = c • w.ψ t

-- @@ Proof
lemma evol (w : World) (a k : ℕ) : w.ψ (a + k) = (w.U ^ k).mulVec (w.ψ a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, w.hψ, ih, Matrix.mulVec_mulVec, pow_succ']

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨b, -, _, -, -, hreal⟩ := h
  choose idx ph hph hψeq using hreal
  have hcard : Fintype.card (Fin w.n) < Fintype.card (Fin (w.n + 1)) := by simp
  obtain ⟨x, y, hxy, hfxy⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (w.n + 1) => idx (k : ℕ)) hcard
  have hpair : ∃ s t : ℕ, s < t ∧ t ≤ w.n ∧ idx s = idx t := by
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x, y, Fin.lt_iff_val_lt_val.mp hlt, by have := y.isLt; omega, hfxy⟩
    · exact ⟨y, x, Fin.lt_iff_val_lt_val.mp hlt, by have := x.isLt; omega, hfxy.symm⟩
  obtain ⟨s, t, hst, htn, hidx⟩ := hpair
  have hs0 : ph s ≠ 0 := by
    intro h0
    have := hph s
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hcn : ‖ph t / ph s‖ = 1 := by
    rw [norm_div, hph t, hph s, div_one]
  have hcancel : ph t / ph s * ph s = ph t := by
    first
      | exact div_mul_cancel₀ _ hs0
      | exact div_mul_cancel₀ hs0
      | field_simp
  have hrel : w.ψ t = (ph t / ph s) • w.ψ s := by
    rw [hψeq t, hψeq s, smul_smul, hidx, hcancel]
  refine ⟨t - s, by omega, by omega, ph t / ph s, hcn, ?_⟩
  have hT : w.ψ (t - s) = (ph t / ph s) • w.ψ 0 := by
    have hU : star (w.U ^ s) * w.U ^ s = 1 := by
      have hmem : w.U ^ s ∈ Matrix.unitaryGroup (Fin w.n) ℂ := pow_mem w.hU s
      first
        | exact (Matrix.mem_unitaryGroup_iff').mp hmem
        | exact unitary.star_mul_self_of_mem hmem
        | exact Unitary.star_mul_self_of_mem hmem
    have e1 : w.ψ t = (w.U ^ s).mulVec (w.ψ (t - s)) := by
      have := evol w (t - s) s
      rwa [Nat.sub_add_cancel hst.le] at this
    have e2 : w.ψ s = (w.U ^ s).mulVec (w.ψ 0) := by
      have := evol w 0 s
      rwa [Nat.zero_add] at this
    have key : (w.U ^ s).mulVec (w.ψ (t - s))
        = (w.U ^ s).mulVec ((ph t / ph s) • w.ψ 0) := by
      rw [← e1, Matrix.mulVec_smul, ← e2]
      exact hrel
    calc w.ψ (t - s) = (star (w.U ^ s) * w.U ^ s).mulVec (w.ψ (t - s)) := by
          rw [hU, Matrix.one_mulVec]
      _ = (star (w.U ^ s)).mulVec ((w.U ^ s).mulVec (w.ψ (t - s))) := by
          rw [Matrix.mulVec_mulVec]
      _ = (star (w.U ^ s)).mulVec ((w.U ^ s).mulVec ((ph t / ph s) • w.ψ 0)) := by
          rw [key]
      _ = (ph t / ph s) • w.ψ 0 := by
          rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  intro r
  rw [Nat.add_comm r (t - s), evol w (t - s) r, hT, Matrix.mulVec_smul, ← evol w 0 r,
    Nat.zero_add]

/-- Rotation with cosine 3/5 and sine 4/5 (an infinite-order unitary). -/
def rot : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3/5, -(4/5)], ![4/5, 3/5]]

def psi0 : Fin 2 → ℂ := ![1, 0]

lemma star35 : star (3/5 : ℂ) = 3/5 := by
  have h : ((3/5 : ℝ) : ℂ) = 3/5 := by norm_num
  rw [← h]
  exact Complex.conj_ofReal _

lemma star45 : star (4/5 : ℂ) = 4/5 := by
  have h : ((4/5 : ℝ) : ℂ) = 4/5 := by norm_num
  rw [← h]
  exact Complex.conj_ofReal _

lemma rot_unitary : rot ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
      | ((simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star35, star45,
            star_neg] <;> norm_num) <;> done)
      | ((simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
            Complex.star_def, map_div₀, map_neg, map_ofNat] <;> norm_num) <;> done)

def rotWorld : World where
  n := 2
  U := rot
  hU := rot_unitary
  ψ := fun t => (rot ^ t).mulVec psi0
  hψ := fun t => by
    show (rot ^ (t + 1)).mulVec psi0 = rot.mulVec ((rot ^ t).mulVec psi0)
    rw [pow_succ', ← Matrix.mulVec_mulVec]
  hnorm := by
    show ∑ i, ‖((rot ^ 0).mulVec psi0) i‖ ^ 2 = 1
    simp [psi0, Fin.sum_univ_two]
  m := 0
  A := fun k => k.elim0
  hA := fun k => k.elim0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨rotWorld, ?_⟩
  rintro ⟨T, hT1, hTn, c, -, hper⟩
  have hT : T = 1 ∨ T = 2 := by
    have : T ≤ 2 := hTn
    omega
  rcases hT with rfl | rfl
  · have h0 : (rot ^ (0 + 1)).mulVec psi0 = c • (rot ^ 0).mulVec psi0 := hper 0
    rw [Nat.zero_add, pow_zero, pow_one, Matrix.one_mulVec] at h0
    have h1 := congrFun h0 (1 : Fin 2)
    simp [rot, psi0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 <;>
      norm_num at h1
  · have h0 : (rot ^ (0 + 2)).mulVec psi0 = c • (rot ^ 0).mulVec psi0 := hper 0
    rw [Nat.zero_add, pow_zero, Matrix.one_mulVec, pow_two, ← Matrix.mulVec_mulVec] at h0
    have h1 := congrFun h0 (1 : Fin 2)
    simp [rot, psi0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 <;>
      norm_num at h1
