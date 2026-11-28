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
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x →
    ∀ n : ℕ, 0 < n → ∀ q : ℚ, x ^ n = (q : ℝ) → ∃ r : ℚ, x = (r : ℝ)

-- @@ Proof
theorem pow_eq_rat_isAlgebraic (x : ℝ) (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq : x ^ n = (q : ℝ)) : IsAlgebraic ℚ x := by
  first
  | (refine ⟨Polynomial.X ^ n - Polynomial.C q, Polynomial.X_pow_sub_C_ne_zero hn q, ?_⟩
     rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hq]
     simp)
  | (refine ⟨Polynomial.X ^ n - Polynomial.C q, Polynomial.X_pow_sub_C_ne_zero hn q, ?_⟩
     simp [hq])
  | (apply IsAlgebraic.of_pow hn
     rw [hq]
     exact isAlgebraic_algebraMap q)

theorem main : Hypothesis → Result := by
  intro h b hb x hx n hn q hq
  rcases h b hb x hx with hr | ht
  · exact hr
  · exact absurd (pow_eq_rat_isAlgebraic x n hn q hq) ht
