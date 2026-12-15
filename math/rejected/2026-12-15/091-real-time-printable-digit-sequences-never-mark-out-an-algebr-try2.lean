-- @@ Hyp
/-- A digit sequence `d : ℕ → Fin b` can be computed in real time: a multi-stack
machine (Mathlib's `Turing.TM2`, with finitely many stacks, finite stack alphabets,
finitely many labels and a finite internal state) runs from the start configuration,
where every stack is empty. It never halts, and right after step `n + 1` its
internal state shows the `n`-th digit. So it prints exactly one digit per step. -/
def RealTimeComputableSeq (b : ℕ) (d : ℕ → Fin b) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
    (Γ : K → Type) (_ : ∀ k, Fintype (Γ k))
    (Λ : Type) (_ : Fintype Λ) (σ : Type) (_ : Fintype σ)
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (q₀ : Λ) (v₀ : σ) (out : σ → Fin b)
    (c : ℕ → Turing.TM2.Cfg Γ Λ σ),
      c 0 = ⟨some q₀, v₀, fun _ => []⟩ ∧
      ∀ n, Turing.TM2.step M (c n) = some (c (n + 1)) ∧ out (c (n + 1)).var = d n

/-- A real number `x` can be computed in real time in base `b` if some base-`b`
expansion of its fractional part has a digit sequence that can be computed in
real time. -/
def RealTimeComputableReal (b : ℕ) (x : ℝ) : Prop :=
  ∃ d : ℕ → Fin b, RealTimeComputableSeq b d ∧
    HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x)

/-- Hartmanis–Stearns conjecture: every real number that can be computed in real
time in some base `b ≥ 2` is either rational or transcendental. -/
def Hypothesis : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x →
    (∃ q : ℚ, x = (q : ℝ)) ∨ Transcendental ℚ x

-- @@ Stmt
/-- The base-`c` value of the 0/1 pattern that marks the positions where the digit
of `d` lies in the group `A`. -/
def markValue (b c : ℕ) (A : Finset (Fin b)) (d : ℕ → Fin b) : ℝ :=
  ∑' n : ℕ, (if d n ∈ A then (1 : ℝ) else 0) / (c : ℝ) ^ (n + 1)

/-- For a digit sequence printable in real time and a digit group `A` that is a
proper subset with at least two elements, the base-`c` value of the occurrence
pattern of `A` is never an algebraic irrational, in any base `c ≥ 2`; in
particular it is never `√2 - 1`. -/
def Result : Prop :=
  ∀ b : ℕ, ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ A : Finset (Fin b), 2 ≤ A.card → A.card < b →
      ∀ c : ℕ, 2 ≤ c →
        (IsAlgebraic ℚ (markValue b c A d) → ∃ q : ℚ, markValue b c A d = (q : ℝ)) ∧
          markValue b c A d ≠ Real.sqrt 2 - 1

-- @@ Proof
/-- Recoding the read-out: real-time computability is preserved by composing the
digit read-out with any map of alphabets, in particular into any other base. -/
lemma recode {b c : ℕ} {d : ℕ → Fin b} (h : RealTimeComputableSeq b d)
    (φ : Fin b → Fin c) : RealTimeComputableSeq c (fun n => φ (d n)) := by
  obtain ⟨K, iK, dK, Γ, iΓ, Λ, iΛ, σ, iσ, M, q₀, v₀, out, cf, h0, hstep⟩ := h
  exact ⟨K, iK, dK, Γ, iΓ, Λ, iΛ, σ, iσ, M, q₀, v₀, fun v => φ (out v), cf, h0,
    fun n => ⟨(hstep n).1, by
      show φ (out (cf (n + 1)).var) = φ (d n)
      rw [(hstep n).2]⟩⟩

lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := by
  first
    | exact Real.sq_sqrt (by norm_num)
    | (rw [sq]; exact Real.mul_self_sqrt (by norm_num))

lemma algebraic_sqrt_two_sub_one : IsAlgebraic ℚ (Real.sqrt 2 - 1) := by
  refine ⟨Polynomial.X ^ 2 + 2 * Polynomial.X - 1, ?_, ?_⟩
  · intro h
    have h2 := congrArg (Polynomial.eval (0 : ℚ)) h
    first
      | simp at h2
      | norm_num at h2
  · simp only [map_sub, map_add, map_pow, map_mul, map_one, map_ofNat, Polynomial.aeval_X]
    first
      | linear_combination sqrt_two_sq
      | nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

theorem main : Hypothesis → Result := by
  intro H b d hd A _hA2 _hAb c hc
  have hc0 : 0 < c := by omega
  have h1lt : 1 < c := by omega
  have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hMdef : markValue b c A d
      = ∑' n : ℕ, (if d n ∈ A then (1 : ℝ) else 0) / (c : ℝ) ^ (n + 1) := rfl
  -- pointwise bound by a geometric series
  have hbound : ∀ n : ℕ, (if d n ∈ A then (1 : ℝ) else 0) / (c : ℝ) ^ (n + 1)
      ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have h1 : (if d n ∈ A then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
    have h3 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have h2 : (2 : ℝ) ^ (n + 1) ≤ (c : ℝ) ^ (n + 1) := by
      first
        | exact pow_le_pow_left (by norm_num) hcR _
        | exact pow_le_pow_left₀ (by norm_num) hcR _
        | (gcongr <;> first | exact hcR | norm_num)
    have h4 : (0 : ℝ) < (c : ℝ) ^ (n + 1) := lt_of_lt_of_le h3 h2
    rw [div_pow, one_pow]
    first
      | (rw [div_le_div_iff h4 h3]; exact mul_le_mul h1 h2 h3.le zero_le_one)
      | (rw [div_le_div_iff_of_pos h4 h3]; exact mul_le_mul h1 h2 h3.le zero_le_one)
      | (gcongr <;> first | exact h1 | exact h2 | positivity | norm_num)
  have hnn : ∀ n : ℕ, 0 ≤ (if d n ∈ A then (1 : ℝ) else 0) / (c : ℝ) ^ (n + 1) := by
    intro n
    apply div_nonneg
    · split <;> norm_num
    · positivity
  have hfun : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ => 1 / 2 / 2 ^ n := by
    funext n
    rw [div_pow, one_pow, pow_succ]
    first | ring | field_simp
  have hgeo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    first
      | (rw [hfun]; exact hasSum_geometric_two' 1)
      | (rw [hfun]; simpa using hasSum_geometric_two' 1)
      | (have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
            (by norm_num : (1/2:ℝ) < 1)).mul_left (1/2)
         norm_num at h
         simpa [pow_succ'] using h)
  have hsum : Summable (fun n : ℕ => (if d n ∈ A then (1 : ℝ) else 0) / (c : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le hnn hbound hgeo.summable
  set y := markValue b c A d with hy
  have hy' : HasSum (fun n : ℕ => (if d n ∈ A then (1 : ℝ) else 0) / (c : ℝ) ^ (n + 1)) y := by
    rw [hMdef]; exact hsum.hasSum
  have h0le : 0 ≤ y := by rw [hMdef]; exact tsum_nonneg hnn
  have hle1 : y ≤ 1 := hasSum_le hbound hy' hgeo
  have hcast : ∀ n : ℕ,
      ((((if d n ∈ A then (⟨1, h1lt⟩ : Fin c) else ⟨0, hc0⟩) : Fin c) : ℕ) : ℝ)
        = (if d n ∈ A then (1 : ℝ) else 0) := by
    intro n
    by_cases hmem : d n ∈ A <;> simp [hmem]
  rcases lt_or_eq_of_le hle1 with hlt | heq
  · -- the marker value is a genuine fractional part: apply the hypothesis in base c
    have hfr : Int.fract y = y := Int.fract_eq_self.2 ⟨h0le, hlt⟩
    have hdich : (∃ q : ℚ, y = (q : ℝ)) ∨ Transcendental ℚ y := by
      refine H c hc y ⟨fun n => if d n ∈ A then (⟨1, h1lt⟩ : Fin c) else ⟨0, hc0⟩,
        recode hd (fun a => if a ∈ A then (⟨1, h1lt⟩ : Fin c) else ⟨0, hc0⟩), ?_⟩
      rw [hfr]
      simp only [hcast]
      exact hy'
    constructor
    · intro halg
      rcases hdich with ⟨q, hq⟩ | htr
      · exact ⟨q, hq⟩
      · have htr' : ¬ IsAlgebraic ℚ y := htr
        exact absurd halg htr'
    · intro hsqrt
      rcases hdich with ⟨q, hq⟩ | htr
      · refine irrational_sqrt_two ⟨q + 1, ?_⟩
        push_cast
        linarith
      · have htr' : ¬ IsAlgebraic ℚ y := htr
        apply htr'
        rw [hsqrt]
        exact algebraic_sqrt_two_sub_one
  · -- degenerate case: the marker value equals 1
    constructor
    · intro _
      exact ⟨1, by rw [heq]; norm_num⟩
    · intro hsqrt
      have h2 : Real.sqrt 2 = 2 := by linarith
      have hs := sqrt_two_sq
      rw [h2] at hs
      norm_num at hs

/-- The class of machines in the statement is not empty: a constant digit sequence
is printed in real time by a one-label, one-state machine that just loops. -/
theorem const_realTime (b : ℕ) (a : Fin b) : RealTimeComputableSeq b (fun _ => a) :=
  ⟨Unit, inferInstance, inferInstance, fun _ => Unit, fun _ => inferInstance, Unit,
    inferInstance, Unit, inferInstance, fun _ => Turing.TM2.Stmt.goto fun _ => (), (), (),
    fun _ => a, fun _ => ⟨some (), (), fun _ => []⟩, rfl,
    fun _ => ⟨by first | rfl | simp [Turing.TM2.step, Turing.TM2.stepAux], rfl⟩⟩
