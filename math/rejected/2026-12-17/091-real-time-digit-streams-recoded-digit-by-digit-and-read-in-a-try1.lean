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
/-- The real number obtained by reading a digit stream `e` as a base-`c` expansion. -/
def recodedValue (c : ℕ) (e : ℕ → Fin c) : ℝ :=
  ∑' n, ((e n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)

/-- Recoding the output of any real-time machine digit by digit and reading it
in any base `c ≥ 2` never produces an irrational algebraic number. -/
def Result : Prop :=
  ∀ (b c : ℕ), 2 ≤ c → ∀ (d : ℕ → Fin b), RealTimeComputableSeq b d →
    ∀ f : Fin b → Fin c,
      (∃ q : ℚ, recodedValue c (f ∘ d) = (q : ℝ)) ∨
        Transcendental ℚ (recodedValue c (f ∘ d))

-- @@ Proof
lemma rt_recode {b c : ℕ} {d : ℕ → Fin b} (hd : RealTimeComputableSeq b d)
    (f : Fin b → Fin c) : RealTimeComputableSeq c (f ∘ d) := by
  unfold RealTimeComputableSeq at hd ⊢
  obtain ⟨K, hK, hKd, Γ, hΓ, Λ, hΛ, σ, hσ, M, q₀, v₀, out, cf, h0, hs⟩ := hd
  exact ⟨K, hK, hKd, Γ, hΓ, Λ, hΛ, σ, hσ, M, q₀, v₀, f ∘ out, cf, h0,
    fun n => ⟨(hs n).1, congrArg f (hs n).2⟩⟩

lemma term_bound (c : ℕ) (hc : 2 ≤ c) (e : ℕ → Fin c) (n : ℕ) :
    0 ≤ ((e n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1) ∧
      ((e n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1) ≤ ((c : ℝ) - 1) / c * (1 / (c : ℝ)) ^ n := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  refine ⟨by positivity, ?_⟩
  have hg : ((c : ℝ) - 1) / c * (1 / (c : ℝ)) ^ n = ((c : ℝ) - 1) / (c : ℝ) ^ (n + 1) := by
    rw [div_eq_mul_inv _ ((c : ℝ) ^ (n + 1)), pow_succ, mul_inv, one_div, inv_pow]
    ring
  rw [hg]
  have h1 : (e n : ℕ) < c := (e n).isLt
  have h2 : ((e n : ℕ) : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
  gcongr
  linarith

lemma geom (c : ℕ) (hc : 2 ≤ c) :
    HasSum (fun n : ℕ => ((c : ℝ) - 1) / c * (1 / (c : ℝ)) ^ n) 1 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc1 : (c : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < (c : ℝ) - 1).ne'
  have hr0 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
  have hr1 : 1 / (c : ℝ) < 1 := by rw [div_lt_one hc0]; linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (((c : ℝ) - 1) / c)
  have key : (1 : ℝ) - 1 / c = ((c : ℝ) - 1) / c := by
    rw [sub_div, div_self hc0.ne']
  rw [key, mul_inv_cancel₀ (div_ne_zero hc1 hc0.ne')] at h
  exact h

lemma summable_term (c : ℕ) (hc : 2 ≤ c) (e : ℕ → Fin c) :
    Summable (fun n => ((e n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)) :=
  Summable.of_nonneg_of_le (fun n => (term_bound c hc e n).1)
    (fun n => (term_bound c hc e n).2) (geom c hc).summable

lemma value_bounds (c : ℕ) (hc : 2 ≤ c) (e : ℕ → Fin c) :
    0 ≤ recodedValue c e ∧ recodedValue c e ≤ 1 := by
  unfold recodedValue
  exact ⟨tsum_nonneg (fun n => (term_bound c hc e n).1),
    hasSum_le (fun n => (term_bound c hc e n).2) (summable_term c hc e).hasSum (geom c hc)⟩

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro b c hc d hd f
  obtain ⟨h0, h1⟩ := value_bounds c hc (f ∘ d)
  rcases lt_or_eq_of_le h1 with hlt | heq
  · have hfr : Int.fract (recodedValue c (f ∘ d)) = recodedValue c (f ∘ d) :=
      Int.fract_eq_self.mpr ⟨h0, hlt⟩
    apply H c hc
    unfold RealTimeComputableReal
    refine ⟨f ∘ d, rt_recode hd f, ?_⟩
    rw [hfr]
    unfold recodedValue
    exact (summable_term c hc (f ∘ d)).hasSum
  · left
    exact ⟨1, by rw [heq]; simp⟩
