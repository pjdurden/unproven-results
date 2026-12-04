-- @@ Hyp
/-- Total work space of a TM2 configuration: the sum of the lengths of all its stacks. -/
def cfgSize (tm : Turing.FinTM2) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) : ℕ :=
  ∑ k ∈ @Finset.univ tm.K tm.kFin, (c.stk k).length

/-- `f` is a decision problem in P: a Mathlib finite TM2 machine computes it in polynomial
time. Inputs are binary strings, encoded as themselves; the output bit `b` is encoded as `[b]`. -/
def InP (f : List Bool → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (fun b : Bool => [b]) f)

/-- `f` is a decision problem in PSPACE: some finite TM2 machine halts on every input with
output `[f a]`, and every configuration on its run uses at most polynomially many stack
cells, measured in the input length. -/
def InPSPACE (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)])) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

/-- P = PSPACE. It is already known that P ⊆ PSPACE, so the open claim is the reverse
inclusion: every problem solvable in polynomial space is solvable in polynomial time. -/
def Hypothesis : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InP f

-- @@ Stmt
/-- `f` is decided by a finite TM2 machine (input encoded as itself, output bit `b` as `[b]`)
whose running time on inputs of length `n` is at most `T n` steps. -/
def DecidableWithin (f : List Bool → Bool) (T : ℕ → ℝ) : Prop :=
  ∃ P : Turing.TM2ComputableInTime (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ n : ℕ, (P.time n : ℝ) ≤ T n

/-- Every polynomial-space decision problem is decidable in time `C * r ^ n` for every
base `r > 1`, that is, in time `2 ^ (ε n)` for every `ε > 0`. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, DecidableWithin f (fun n => C * r ^ n)

-- @@ Proof
theorem poly_eval_le (q : Polynomial ℕ) (n : ℕ) :
    q.eval n ≤ q.eval 1 * (n ^ q.natDegree + 1) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  have hi' : i ≤ q.natDegree := by
    have := Finset.mem_range.mp hi
    omega
  rcases Nat.eq_zero_or_pos i with h' | h'
  · subst h'
    rw [pow_zero]
    exact Nat.le_add_left 1 _
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [zero_pow (Nat.pos_iff_ne_zero.mp h')]
      exact Nat.zero_le _
    · exact le_trans (Nat.pow_le_pow_right h hi') (Nat.le_succ _)

theorem pow_le_mul_geom (d : ℕ) (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, ∀ n : ℕ, (n : ℝ) ^ d ≤ C * r ^ n := by
  obtain ⟨c, hc⟩ := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d hr).isBigO.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hc
  refine ⟨max c 0 + (N : ℝ) ^ d, fun n => ?_⟩
  have hr0 : (0 : ℝ) ≤ r ^ n := pow_nonneg (by linarith) n
  have hr1 : (1 : ℝ) ≤ r ^ n := one_le_pow₀ hr.le
  have hNd : (0 : ℝ) ≤ (N : ℝ) ^ d := by positivity
  have hnd : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
  rw [add_mul]
  rcases le_or_gt N n with h | h
  · have h1 : ‖(n : ℝ) ^ d‖ ≤ c * ‖r ^ n‖ := hN n h
    rw [Real.norm_of_nonneg hnd, Real.norm_of_nonneg hr0] at h1
    have h2 : c * r ^ n ≤ max c 0 * r ^ n :=
      mul_le_mul_of_nonneg_right (le_max_left c 0) hr0
    have h3 : (0 : ℝ) ≤ (N : ℝ) ^ d * r ^ n := mul_nonneg hNd hr0
    linarith
  · have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.le
    have h1 : (n : ℝ) ^ d ≤ (N : ℝ) ^ d := by gcongr
    have h2 : (0 : ℝ) ≤ max c 0 * r ^ n := mul_nonneg (le_max_right c 0) hr0
    have h3 : (N : ℝ) ^ d ≤ (N : ℝ) ^ d * r ^ n := le_mul_of_one_le_right hNd hr1
    linarith

theorem poly_le_mul_geom (q : Polynomial ℕ) (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, ∀ n : ℕ, ((q.eval n : ℕ) : ℝ) ≤ C * r ^ n := by
  obtain ⟨C, hC⟩ := pow_le_mul_geom q.natDegree r hr
  refine ⟨((q.eval 1 : ℕ) : ℝ) * (C + 1), fun n => ?_⟩
  have h1 : ((q.eval n : ℕ) : ℝ) ≤ ((q.eval 1 : ℕ) : ℝ) * ((n : ℝ) ^ q.natDegree + 1) := by
    have := poly_eval_le q n
    exact_mod_cast this
  have h2 : (n : ℝ) ^ q.natDegree + 1 ≤ (C + 1) * r ^ n := by
    have h3 := hC n
    have hr1 : (1 : ℝ) ≤ r ^ n := one_le_pow₀ hr.le
    rw [add_mul, one_mul]
    linarith
  calc ((q.eval n : ℕ) : ℝ) ≤ ((q.eval 1 : ℕ) : ℝ) * ((n : ℝ) ^ q.natDegree + 1) := h1
    _ ≤ ((q.eval 1 : ℕ) : ℝ) * ((C + 1) * r ^ n) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((q.eval 1 : ℕ) : ℝ) * (C + 1) * r ^ n := by ring

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  unfold Result
  intro f hf r hr
  have hP : InP f := hH f hf
  unfold InP at hP
  obtain ⟨P⟩ := hP
  obtain ⟨C, hC⟩ := poly_le_mul_geom P.time r hr
  refine ⟨C, ?_⟩
  unfold DecidableWithin
  exact ⟨⟨P.toTM2ComputableAux, fun n => P.time.eval n, P.outputsFun⟩, fun n => hC n⟩
