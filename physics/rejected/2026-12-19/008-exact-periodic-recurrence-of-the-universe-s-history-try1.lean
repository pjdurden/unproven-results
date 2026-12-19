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
/-- The history of the world is exactly periodic up to a global phase:
after some positive number `p` of Planck ticks the state returns to itself
(times a unit complex number), at every time. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t

-- @@ Proof
lemma unit_inj (w : World) {v v' : Fin w.n → ℂ}
    (h : w.U.mulVec v = w.U.mulVec v') : v = v' := by
  have hU' : star w.U * w.U = 1 := by
    first
      | exact (Matrix.mem_unitaryGroup_iff').mp w.hU
      | exact unitary.star_mul_self_of_mem w.hU
      | exact Unitary.star_mul_self_of_mem w.hU
      | exact w.hU.1
  calc v = (star w.U * w.U).mulVec v := by rw [hU', Matrix.one_mulVec]
    _ = (star w.U).mulVec (w.U.mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = (star w.U).mulVec (w.U.mulVec v') := by rw [h]
    _ = v' := by rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]

lemma fwd (w : World) (a b : ℕ) (d : ℂ) (h : w.ψ a = d • w.ψ b) :
    ∀ s, w.ψ (a + s) = d • w.ψ (b + s) := by
  intro s
  induction s with
  | zero => simp only [add_zero]; exact h
  | succ s ih =>
    rw [← add_assoc, ← add_assoc, w.hψ, w.hψ, ih, Matrix.mulVec_smul]

lemma back (w : World) (d : ℂ) :
    ∀ k a b : ℕ, w.ψ (a + k) = d • w.ψ (b + k) → w.ψ a = d • w.ψ b := by
  intro k
  induction k with
  | zero => intro a b h; simp only [add_zero] at h; exact h
  | succ k ih =>
    intro a b h
    apply ih
    apply unit_inj w
    rw [← w.hψ, Matrix.mulVec_smul, ← w.hψ]
    rw [← add_assoc, ← add_assoc] at h
    exact h

lemma recur (w : World) (x y : ℕ) (hxy : x < y) (d : ℂ) (hd : ‖d‖ = 1)
    (h : w.ψ y = d • w.ψ x) : Result w := by
  obtain ⟨p, rfl⟩ : ∃ p, y = x + p := ⟨y - x, by omega⟩
  refine ⟨p, by omega, d, hd, ?_⟩
  have h0 : w.ψ p = d • w.ψ 0 :=
    back w d x p 0 (by rw [add_comm p x, zero_add]; exact h)
  intro t
  have := fwd w p 0 d h0 t
  rw [zero_add] at this
  rw [add_comm]
  exact this

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨b, -, σ, -, -, hreal⟩ := hw
  choose f c hc hf using hreal
  have hne : ∀ t, c t ≠ 0 := by
    intro t h0
    have := hc t
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨x, y, hxy, hfxy⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ a a', f a = f a' → w.ψ a' = (c a' / c a) • w.ψ a := by
    intro a a' heq
    rw [hf a', hf a, smul_smul, heq]
    first
      | rw [div_mul_cancel₀ (c a') (hne a)]
      | (congr 1; field_simp [hne a])
  have hn : ∀ a a', ‖c a' / c a‖ = 1 := by
    intro a a'
    rw [norm_div, hc, hc, div_one]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact recur w x y hlt _ (hn x y) (key x y hfxy)
  · exact recur w y x hgt _ (hn y x) (key y x hfxy.symm)

/-- The phase `e^{i}`, an eigenvalue that is not a root of unity. -/
def uPh : ℂ := Complex.exp Complex.I

lemma uPh_norm : ‖uPh‖ = 1 := by
  unfold uPh
  first
    | (rw [Complex.norm_exp]; simp)
    | simpa using Complex.norm_exp_ofReal_mul_I 1
    | simp [Complex.norm_exp]

lemma uPh_mul_star : uPh * star uPh = 1 := by
  first
    | (have h := Complex.mul_conj uPh
       rw [Complex.normSq_eq_norm_sq, uPh_norm, one_pow, Complex.ofReal_one] at h
       exact h)
    | (have h := Complex.mul_conj' uPh
       rw [uPh_norm] at h
       simpa using h)
    | simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, uPh_norm]

lemma Ucex_unitary :
    Matrix.diagonal ![1, uPh] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · show (1 : ℂ) * star (1 : ℂ) = 1
    simp
  · show uPh * star uPh = 1
    exact uPh_mul_star

def psiC (t : ℕ) : Fin 2 → ℂ := ![(3/5 : ℂ), (4/5 : ℂ) * uPh ^ t]

lemma psiC_step : ∀ t, psiC (t + 1) = (Matrix.diagonal ![1, uPh]).mulVec (psiC t) := by
  intro t
  funext x
  rw [Matrix.mulVec_diagonal]
  fin_cases x
  · show (3/5 : ℂ) = 1 * (3/5 : ℂ)
    ring
  · show (4/5 : ℂ) * uPh ^ (t + 1) = uPh * ((4/5 : ℂ) * uPh ^ t)
    ring

lemma norm_real_nonneg (r : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  first
    | exact Complex.norm_of_nonneg hr
    | (rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr])
    | simp [abs_of_nonneg hr]

lemma norm35 : ‖(3/5 : ℂ)‖ = 3/5 := by
  have e : (3/5 : ℂ) = ((3/5 : ℝ) : ℂ) := by
    first
      | norm_num
      | (push_cast; ring)
      | simp
  rw [e]
  exact norm_real_nonneg _ (by norm_num)

lemma norm45 : ‖(4/5 : ℂ)‖ = 4/5 := by
  have e : (4/5 : ℂ) = ((4/5 : ℝ) : ℂ) := by
    first
      | norm_num
      | (push_cast; ring)
      | simp
  rw [e]
  exact norm_real_nonneg _ (by norm_num)

lemma psiC_norm : ∑ i, ‖psiC 0 i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  show ‖(3/5 : ℂ)‖ ^ 2 + ‖(4/5 : ℂ) * uPh ^ 0‖ ^ 2 = 1
  rw [pow_zero, mul_one, norm35, norm45]
  norm_num

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 2
            U := Matrix.diagonal ![1, uPh]
            hU := Ucex_unitary
            ψ := psiC
            hψ := psiC_step
            hnorm := psiC_norm
            m := 0
            A := fun k => k.elim0
            hA := fun k => k.elim0 }, ?_⟩
  rintro ⟨p, hp, c, -, hper⟩
  have h0 : (3/5 : ℂ) = c * (3/5) := congrFun (hper 0) 0
  have h1 : (4/5 : ℂ) * uPh ^ (0 + p) = c * ((4/5 : ℂ) * uPh ^ 0) :=
    congrFun (hper 0) 1
  have hc : c = 1 := by linear_combination (-5/3 : ℂ) * h0
  subst hc
  have hup : uPh ^ p = 1 := by
    rw [zero_add] at h1
    linear_combination (5/4 : ℂ) * h1
  unfold uPh at hup
  rw [← Complex.exp_nat_mul] at hup
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hup
  have hr : (p : ℝ) = 2 * n * Real.pi := by
    have := congrArg Complex.im hn
    first
      | (simp at this; linear_combination this)
      | (norm_num at this; linear_combination this)
      | (simp [Complex.mul_im] at this; linarith)
  rcases eq_or_ne n 0 with rfl | hn0
  · have h' : (p : ℝ) = 0 := by simpa using hr
    have h'' : p = 0 := by exact_mod_cast h'
    omega
  · have h2 : (2 * (n : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hn0)
    have hq : (((p : ℚ) / (2 * (n : ℚ)) : ℚ) : ℝ) = Real.pi := by
      push_cast
      rw [div_eq_iff h2]
      linear_combination hr
    first
      | exact irrational_pi ⟨_, hq⟩
      | exact irrational_pi.ne_rat _ hq.symm
      | exact irrational_pi (Set.mem_range.mpr ⟨_, hq⟩)
