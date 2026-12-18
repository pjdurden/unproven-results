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
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x → Irrational x →
    ∀ y : ℝ, IsAlgebraic ℚ y → ∀ n : ℕ, 0 < n → Irrational (x ^ n + y)

-- @@ Proof
lemma ratCast_isAlgebraic (q : ℚ) : IsAlgebraic ℚ ((q : ℝ)) := by
  first
  | (have h := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q
     rwa [eq_ratCast (algebraMap ℚ ℝ) q] at h)
  | exact isAlgebraic_iff_isIntegral.mpr
      (by
        have h := isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := q)
        rwa [eq_ratCast (algebraMap ℚ ℝ) q] at h)

lemma isAlgebraic_sub' {a c : ℝ} (ha : IsAlgebraic ℚ a) (hc : IsAlgebraic ℚ c) :
    IsAlgebraic ℚ (a - c) := by
  first
  | exact ha.sub hc
  | exact isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp ha).sub (isAlgebraic_iff_isIntegral.mp hc))

lemma isAlgebraic_neg' {a : ℝ} (ha : IsAlgebraic ℚ a) : IsAlgebraic ℚ (-a) := by
  first
  | exact ha.neg
  | exact isAlgebraic_iff_isIntegral.mpr ((isAlgebraic_iff_isIntegral.mp ha).neg)
  | (have h := isAlgebraic_sub' (ratCast_isAlgebraic 0) ha
     simpa using h)

lemma not_algebraic_pow {x : ℝ} (htr : Transcendental ℚ x) {n : ℕ} (hn : 0 < n)
    (h : IsAlgebraic ℚ (x ^ n)) : False := by
  first
  | exact absurd (h.of_pow hn) htr
  | exact absurd h (htr.pow hn)

theorem main : Hypothesis → Result := by
  intro h b hb x hx hirr y hy n hn
  rcases h b hb x hx with ⟨q, hq⟩ | htr
  · subst hq
    exact absurd hirr (Rat.not_irrational q)
  · rintro ⟨q, hq⟩
    have hxn : x ^ n = (q : ℝ) - y := by
      rw [hq]; ring
    have h1 : IsAlgebraic ℚ (x ^ n) := by
      rw [hxn]
      exact isAlgebraic_sub' (ratCast_isAlgebraic q) hy
    exact not_algebraic_pow htr hn h1

theorem reverse : Result → Hypothesis := by
  intro h b hb x hx
  by_cases hr : ∃ q : ℚ, x = (q : ℝ)
  · exact Or.inl hr
  · right
    show ¬ IsAlgebraic ℚ x
    intro halg
    have hirr : Irrational x := by
      rintro ⟨q, hq⟩
      exact hr ⟨q, hq.symm⟩
    have h0 := h b hb x hx hirr (-x) (isAlgebraic_neg' halg) 1 one_pos
    have h00 : x ^ 1 + -x = 0 := by ring
    rw [h00] at h0
    exact absurd h0 (by simpa using Rat.not_irrational 0)
