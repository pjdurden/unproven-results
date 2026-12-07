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
/-- No real-time multi-stack machine prints a digit sequence that agrees, after shifting both
sequences, with a base-`b` expansion of an irrational algebraic number. -/
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, IsAlgebraic ℚ x → Irrational x →
    ∀ e : ℕ → Fin b,
      HasSum (fun n => ((e n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x) →
    ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
      ¬ ∃ j k : ℕ, ∀ n, d (n + j) = e (n + k)

-- @@ Proof
lemma digit_le' (b : ℕ) (a : Fin b) : ((a : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
  have h : (a : ℕ) + 1 ≤ b := by have := a.isLt; omega
  have h' : ((a : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h
  linarith

lemma term_nonneg (b : ℕ) (a : ℕ → Fin b) (n : ℕ) :
    (0 : ℝ) ≤ ((a n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) := by positivity

lemma term_le (b : ℕ) (a : ℕ → Fin b) (n : ℕ) :
    ((a n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) ≤ ((b : ℝ) - 1) / (b : ℝ) ^ (n + 1) := by
  have h := digit_le' b (a n)
  have hp : (0 : ℝ) ≤ (b : ℝ) ^ (n + 1) := by positivity
  first
    | exact div_le_div_of_nonneg_right h hp
    | gcongr

lemma geom_digits (b : ℕ) (hb : 2 ≤ b) :
    HasSum (fun n : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (n + 1)) 1 := by
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have h1 : 1 / (b : ℝ) < 1 := by
    rw [div_lt_one hpos]; linarith
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (((b : ℝ) - 1) / (b : ℝ))
  have e1 : (fun n : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (n + 1))
      = fun n : ℕ => ((b : ℝ) - 1) / (b : ℝ) * (1 / (b : ℝ)) ^ n := by
    funext n
    rw [one_div_pow, div_mul_div_comm, mul_one, ← pow_succ']
  have e2 : ((b : ℝ) - 1) / (b : ℝ) * (1 - 1 / (b : ℝ))⁻¹ = 1 := by
    rw [one_sub_div hpos.ne', mul_inv_cancel₀ (div_ne_zero hb1.ne' hpos.ne')]
  rw [e2] at hg
  rw [e1]
  exact hg

lemma shift_eq' (c y : ℝ) (n j : ℕ) : c / y ^ (n + j + 1) = c / y ^ (n + 1) / y ^ j := by
  rw [div_div, ← pow_add, show n + 1 + j = n + j + 1 by omega]

lemma cancel_pow (c y : ℝ) (hy : y ≠ 0) (k : ℕ) : c / y ^ k * y ^ k = c := by
  rw [div_mul_eq_mul_div, mul_div_assoc, div_self (pow_ne_zero _ hy), mul_one]

theorem main : Hypothesis → Result := by
  intro H b hb x hxalg hxirr e he d hd hex
  obtain ⟨j, k, hjk⟩ := hex
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb0 : (b : ℝ) ≠ 0 := hbpos.ne'
  have h1 := (hasSum_nat_add_iff' k).mpr he
  have h2 := (h1.mul_right ((b : ℝ) ^ k)).div_const ((b : ℝ) ^ j)
  have h3 : HasSum (fun n => ((d (n + j) : ℕ) : ℝ) / (b : ℝ) ^ (n + j + 1))
      ((Int.fract x - ∑ i ∈ Finset.range k, ((e i : ℕ) : ℝ) / (b : ℝ) ^ (i + 1))
        * (b : ℝ) ^ k / (b : ℝ) ^ j) := by
    convert h2 using 1
    funext n
    show ((d (n + j) : ℕ) : ℝ) / (b : ℝ) ^ (n + j + 1)
      = ((e (n + k) : ℕ) : ℝ) / (b : ℝ) ^ (n + k + 1) * (b : ℝ) ^ k / (b : ℝ) ^ j
    rw [shift_eq' _ (b : ℝ) n j, shift_eq' _ (b : ℝ) n k, cancel_pow _ _ hb0 k, hjk n]
  have h4 : HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1))
      ((Int.fract x - ∑ i ∈ Finset.range k, ((e i : ℕ) : ℝ) / (b : ℝ) ^ (i + 1))
        * (b : ℝ) ^ k / (b : ℝ) ^ j
        + ∑ i ∈ Finset.range j, ((d i : ℕ) : ℝ) / (b : ℝ) ^ (i + 1)) := by
    first
      | exact (hasSum_nat_add_iff j).mp h3
      | (rw [← hasSum_nat_add_iff j]; exact h3)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y =
      (Int.fract x - ∑ i ∈ Finset.range k, ((e i : ℕ) : ℝ) / (b : ℝ) ^ (i + 1))
        * (b : ℝ) ^ k / (b : ℝ) ^ j
        + ∑ i ∈ Finset.range j, ((d i : ℕ) : ℝ) / (b : ℝ) ^ (i + 1) := ⟨_, rfl⟩
  have h5 : HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) Y := by
    rw [hY]; exact h4
  have hY0 : 0 ≤ Y := hasSum_le (fun n => term_nonneg b d n) hasSum_zero h5
  have hY1 : Y ≤ 1 := hasSum_le (fun n => term_le b d n) h5 (geom_digits b hb)
  have hbq : (b : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
    exact this.ne'
  have hfr : Int.fract x = x - ((⌊x⌋ : ℤ) : ℝ) := rfl
  obtain ⟨q, c, hc, hYqc⟩ : ∃ q c : ℚ, c ≠ 0 ∧ Y = (q : ℝ) + (c : ℝ) * x := by
    refine ⟨(-((⌊x⌋ : ℤ) : ℚ) - ∑ i ∈ Finset.range k, ((e i : ℕ) : ℚ) / (b : ℚ) ^ (i + 1))
        * ((b : ℚ) ^ k / (b : ℚ) ^ j)
        + ∑ i ∈ Finset.range j, ((d i : ℕ) : ℚ) / (b : ℚ) ^ (i + 1),
      (b : ℚ) ^ k / (b : ℚ) ^ j, div_ne_zero (pow_ne_zero _ hbq) (pow_ne_zero _ hbq), ?_⟩
    rw [hY, hfr]
    push_cast
    ring
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hlt : Y < 1 := by
    rcases lt_or_eq_of_le hY1 with h | h
    · exact h
    · exfalso
      apply hxirr
      exact ⟨(1 - q) / c, by
        push_cast
        rw [div_eq_iff hc']
        linear_combination hYqc - h⟩
  have hfrY : Int.fract Y = Y := Int.fract_eq_self.mpr ⟨hY0, hlt⟩
  have hRT : RealTimeComputableReal b Y := ⟨d, hd, by rw [hfrY]; exact h5⟩
  rcases H b hb Y hRT with ⟨r, hr⟩ | htr
  · apply hxirr
    exact ⟨(r - q) / c, by
      push_cast
      rw [div_eq_iff hc']
      linear_combination hYqc - hr⟩
  · have hxi : IsIntegral ℚ x := isAlgebraic_iff_isIntegral.mp hxalg
    have hq1 : IsIntegral ℚ (algebraMap ℚ ℝ q) := isIntegral_algebraMap
    have hc1 : IsIntegral ℚ (algebraMap ℚ ℝ c) := isIntegral_algebraMap
    have eq1 : algebraMap ℚ ℝ q = (q : ℝ) := by first | rfl | simp
    have eq2 : algebraMap ℚ ℝ c = (c : ℝ) := by first | rfl | simp
    rw [eq1] at hq1
    rw [eq2] at hc1
    have hYi : IsIntegral ℚ Y := by
      rw [hYqc]
      exact hq1.add (hc1.mul hxi)
    exact htr (isAlgebraic_iff_isIntegral.mpr hYi)

theorem reverse : Result → Hypothesis := by
  intro R b hb x hx
  rcases hx with ⟨d, hd, hsum⟩
  by_cases hrat : ∃ q : ℚ, x = (q : ℝ)
  · exact Or.inl hrat
  · right
    intro halg
    have hirr : Irrational x := by
      rintro ⟨q, hq⟩
      exact hrat ⟨q, hq.symm⟩
    exact R b hb x halg hirr d hsum d hd ⟨0, 0, fun n => rfl⟩
