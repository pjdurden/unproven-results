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
/-- The number whose base-`b` digits are the 0/1 sequence `d`, i.e. `Σ_{d n = 1} b^{-(n+1)}`. -/
def binaryValue (d : ℕ → Fin 2) (b : ℕ) : ℝ :=
  ∑' n, ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)

/-- For every 0/1 sequence printed in real time and every base `b ≥ 2`, the number with
those digits in base `b` is rational or transcendental. -/
def Result : Prop :=
  ∀ d : ℕ → Fin 2, RealTimeComputableSeq 2 d → ∀ b : ℕ, 2 ≤ b →
    (∃ q : ℚ, binaryValue d b = (q : ℝ)) ∨ Transcendental ℚ (binaryValue d b)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro H d hd b hb
  unfold RealTimeComputableSeq at hd
  obtain ⟨K, hK, hKd, Γ, hΓ, Λ, hΛ, σ, hσ, M, q₀, v₀, out, c, hc0, hc⟩ := hd
  have hb2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  unfold binaryValue
  set f : ℕ → ℝ := fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) with hf
  have hnn : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]
    positivity
  have hle : ∀ n, f n ≤ 1 / 2 / 2 ^ n := by
    intro n
    have h1 : ((d n : ℕ) : ℝ) ≤ 1 := by
      have := (d n).isLt
      exact_mod_cast Nat.lt_succ_iff.mp this
    calc f n ≤ 1 / (b : ℝ) ^ (n + 1) := by
            simp only [hf]
            gcongr
      _ ≤ 1 / (2 : ℝ) ^ (n + 1) := by gcongr
      _ = 1 / 2 / 2 ^ n := by ring
  have hgeo := hasSum_geometric_two' (1 : ℝ)
  have hsum : Summable f := Summable.of_nonneg_of_le hnn hle hgeo.summable
  have hx1 : ∑' n, f n ≤ 1 := hasSum_le hle hsum.hasSum hgeo
  have hx0 : 0 ≤ ∑' n, f n := tsum_nonneg hnn
  rcases hx1.lt_or_eq with hlt | heq
  · apply H b hb
    unfold RealTimeComputableReal
    refine ⟨fun n => ⟨(d n : ℕ), lt_of_lt_of_le (d n).isLt hb⟩, ?_, ?_⟩
    · unfold RealTimeComputableSeq
      refine ⟨K, hK, hKd, Γ, hΓ, Λ, hΛ, σ, hσ, M, q₀, v₀,
        fun v => ⟨(out v : ℕ), lt_of_lt_of_le (out v).isLt hb⟩, c, hc0,
        fun n => ⟨(hc n).1, ?_⟩⟩
      apply Fin.ext
      show ((out (c (n + 1)).var : ℕ)) = ((d n : ℕ))
      rw [(hc n).2]
    · rw [Int.fract_eq_self.mpr ⟨hx0, hlt⟩]
      exact hsum.hasSum
  · left
    exact ⟨1, by simp [heq]⟩
