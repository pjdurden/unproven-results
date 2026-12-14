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
lemma digit_lt (b : ℕ) (hb : 0 < b) (y : ℝ) : ⌊(b : ℝ) * Int.fract y⌋₊ < b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h0 : 0 ≤ (b : ℝ) * Int.fract y := mul_nonneg hb'.le (Int.fract_nonneg y)
  rw [Nat.floor_lt h0]
  exact mul_lt_of_lt_one_right hb' (Int.fract_lt_one y)

/-- The greedy base-`b` digits of `x`: the `n`-th digit is `⌊b * fract (b^n * x)⌋`,
i.e. `⌊b^(n+1) x⌋ mod b`. -/
def greedyDigit (b : ℕ) (hb : 0 < b) (x : ℝ) (n : ℕ) : Fin b :=
  ⟨⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * x)⌋₊, digit_lt b hb _⟩

def Result : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (x : ℝ), Irrational x → IsAlgebraic ℚ x →
    ¬ RealTimeComputableSeq b (greedyDigit b (by omega) x)

-- @@ Proof
lemma step (b : ℕ) (x : ℝ) (k : ℕ) :
    Int.fract ((b : ℝ) ^ (k + 1) * x)
      = (b : ℝ) * Int.fract ((b : ℝ) ^ k * x)
        - (⌊(b : ℝ) * Int.fract ((b : ℝ) ^ k * x)⌋₊ : ℝ) := by
  have h0 : 0 ≤ (b : ℝ) * Int.fract ((b : ℝ) ^ k * x) :=
    mul_nonneg (Nat.cast_nonneg b) (Int.fract_nonneg _)
  rw [Int.fract_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · linarith [Nat.floor_le h0]
  · linarith [Nat.lt_floor_add_one ((b : ℝ) * Int.fract ((b : ℝ) ^ k * x))]
  · generalize ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ k * x)⌋₊ = N
    refine ⟨(b : ℤ) * ⌊(b : ℝ) ^ k * x⌋ + (N : ℤ), ?_⟩
    unfold Int.fract
    push_cast
    ring

lemma partial_sum (b : ℕ) (hb : 0 < b) (x : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N,
        (⌊(b : ℝ) * Int.fract ((b : ℝ) ^ i * x)⌋₊ : ℝ) / (b : ℝ) ^ (i + 1)
      = Int.fract x - Int.fract ((b : ℝ) ^ N * x) / (b : ℝ) ^ N := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, step b x N]
    field_simp
    ring

lemma greedy_hasSum (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (h0 : 0 < b) :
    HasSum (fun n => ((greedyDigit b h0 x n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1))
      (Int.fract x) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast h0
  have hb1' : 1 < b := by omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb1'
  have hnn : ∀ n, 0 ≤ ((greedyDigit b h0 x n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) :=
    fun n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg hbpos.le _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hr0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have hr1 : (1 : ℝ) / b < 1 := by rw [div_lt_one hbpos]; exact hb1
  have hlim : Filter.Tendsto (fun N : ℕ => Int.fract ((b : ℝ) ^ N * x) / (b : ℝ) ^ N)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero
      (fun N => div_nonneg (Int.fract_nonneg _) (pow_nonneg hbpos.le _))
      (fun N => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    rw [one_div_pow]
    have hp : (0 : ℝ) < (b : ℝ) ^ N := pow_pos hbpos N
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le hp.le
  have hc : Filter.Tendsto (fun _ : ℕ => Int.fract x) Filter.atTop (nhds (Int.fract x)) :=
    tendsto_const_nhds
  have h2 := hc.sub hlim
  rw [sub_zero] at h2
  refine h2.congr (fun N => ?_)
  exact (partial_sum b h0 x N).symm

theorem main : Hypothesis → Result := by
  intro H b hb x hirr halg hrt
  have hx : RealTimeComputableReal b x := ⟨_, hrt, greedy_hasSum b hb x _⟩
  rcases H b hb x hx with ⟨q, hq⟩ | ht
  · exact hirr.ne_rat q hq
  · exact ht halg
