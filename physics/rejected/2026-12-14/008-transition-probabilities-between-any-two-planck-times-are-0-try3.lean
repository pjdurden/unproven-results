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
/-- Transition amplitude `⟨ψ(s)|ψ(t)⟩` between the actual states of the universe at ticks `s`, `t`. -/
def overlap (w : World) (s t : ℕ) : ℂ := ∑ i, star (w.ψ s i) * w.ψ t i

/-- (1) Transition probabilities between any two times are 0 or 1 (no fractional decay);
(2) the history is exactly periodic up to one global phase. -/
def Result (w : World) : Prop :=
  (∀ s t : ℕ, ‖overlap w s t‖ = 0 ∨ ‖overlap w s t‖ = 1) ∧
  ∃ N : ℕ, 0 < N ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ s : ℕ, w.ψ (s + N) = c • w.ψ s

-- @@ Proof
lemma overlap_basis {n : ℕ} (b : Fin n → Fin n → ℂ)
    (horth : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then 1 else 0)
    (cs ct : ℂ) (i j : Fin n) :
    ∑ k, star ((cs • b i) k) * (ct • b j) k = star cs * ct * (if i = j then (1 : ℂ) else 0) := by
  rw [← horth i j, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma shift (w : World) (s t : ℕ) : w.ψ (s + t) = (w.U ^ s).mulVec (w.ψ t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show s + 1 + t = s + t + 1 by omega, w.hψ, ih, pow_succ', ← Matrix.mulVec_mulVec]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨b, horth, σ, hdet, -, hreal⟩ := h
  refine ⟨?_, ?_⟩
  · intro s t
    obtain ⟨i, cs, hcs, hs⟩ := hreal s
    obtain ⟨j, ct, hct, ht⟩ := hreal t
    have hov : overlap w s t = star cs * ct * (if i = j then (1 : ℂ) else 0) := by
      unfold overlap
      rw [hs, ht]
      exact overlap_basis b horth cs ct i j
    rw [hov]
    by_cases hij : i = j
    · right
      subst hij
      simp [hcs, hct]
    · left
      simp [hij]
  · obtain ⟨i0, c0, hc0, h0⟩ := hreal 0
    have htraj : ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ t = c • b ((σ ^ t) i0) := by
      intro t
      induction t with
      | zero => exact ⟨c0, hc0, by rw [pow_zero, Equiv.Perm.one_apply]; exact h0⟩
      | succ t ih =>
        obtain ⟨c, hc, ht⟩ := ih
        obtain ⟨d, hd, hU⟩ := hdet ((σ ^ t) i0)
        refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
        rw [w.hψ t, ht, Matrix.mulVec_smul, hU, smul_smul, pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨c, hc, hN⟩ := htraj (orderOf σ)
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hN
    have hc0ne : c0 ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hc0
      exact zero_ne_one hc0
    have hb : b i0 = c0⁻¹ • w.ψ 0 := by
      rw [h0, inv_smul_smul₀ hc0ne]
    refine ⟨orderOf σ, orderOf_pos σ, c * c0⁻¹, ?_, ?_⟩
    · rw [norm_mul, norm_inv, hc, hc0, inv_one, one_mul]
    · intro s
      rw [shift w s (orderOf σ), hN, hb, smul_smul, Matrix.mulVec_smul, ← shift w s 0, add_zero]

lemma starR (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

lemma normAbs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- Pauli-Z, used as the one-step evolution. -/
def zObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

/-- A superposition with amplitudes 3/5 and 4/5. -/
def v0 : Fin 2 → ℂ := ![((3/5 : ℝ) : ℂ), ((4/5 : ℝ) : ℂ)]

def zW : World :=
  { n := 2
    U := zObs
    hU := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [zObs, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    ψ := fun t => (zObs ^ t).mulVec v0
    hψ := fun t => by
      show (zObs ^ (t + 1)).mulVec v0 = zObs.mulVec ((zObs ^ t).mulVec v0)
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    hnorm := by
      show ∑ i : Fin 2, ‖((zObs ^ 0).mulVec v0) i‖ ^ 2 = 1
      rw [pow_zero, Matrix.one_mulVec, Fin.sum_univ_two]
      show ‖((3/5 : ℝ) : ℂ)‖ ^ 2 + ‖((4/5 : ℝ) : ℂ)‖ ^ 2 = 1
      rw [normAbs, normAbs, abs_of_pos (by norm_num : (0:ℝ) < 3/5),
        abs_of_pos (by norm_num : (0:ℝ) < 4/5)]
      norm_num
    m := 0
    A := fun k => k.elim0
    hA := fun k => k.elim0 }

def ovVal : ℝ := (3/5 : ℝ) * (3/5) - (4/5) * (4/5)

lemma ov_zW : overlap zW 0 1 = ((ovVal : ℝ) : ℂ) := by
  show ∑ k : Fin 2, star (((zObs ^ 0).mulVec v0) k) * ((zObs ^ 1).mulVec v0) k = ((ovVal : ℝ) : ℂ)
  have e0 : (zObs.mulVec v0) 0 = ((3/5 : ℝ) : ℂ) := by
    simp [zObs, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (zObs.mulVec v0) 1 = -((4/5 : ℝ) : ℂ) := by
    simp [zObs, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [pow_zero, pow_one, Matrix.one_mulVec, Fin.sum_univ_two, e0, e1]
  show star ((3/5 : ℝ) : ℂ) * ((3/5 : ℝ) : ℂ) + star ((4/5 : ℝ) : ℂ) * -((4/5 : ℝ) : ℂ)
    = ((ovVal : ℝ) : ℂ)
  unfold ovVal
  rw [starR, starR, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨zW, ?_⟩
  intro hR
  unfold Result at hR
  obtain ⟨hd, -⟩ := hR
  have h := hd 0 1
  have hv : ovVal = -(7/25) := by unfold ovVal; norm_num
  rw [ov_zW, normAbs, hv, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 7/25)] at h
  norm_num at h
