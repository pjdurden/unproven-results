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
/-- `x` is eventually periodic under the base-`b` shift map `y ↦ Int.fract (b * y)`:
two different shifts of `x` have the same fractional part. For a number written as
`0.d₁d₂d₃…` in base `b`, this says that the digit expansion is eventually periodic. -/
def ShiftEventuallyPeriodic (b : ℕ) (x : ℝ) : Prop :=
  ∃ i j : ℕ, i < j ∧ Int.fract ((b : ℝ) ^ i * x) = Int.fract ((b : ℝ) ^ j * x)

/-- If an algebraic real number has, for one single base `b ≥ 2`, a base-`b` digit
sequence that can be printed in real time, then it is eventually periodic under the
shift in *every* base `c ≥ 2`. -/
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x → IsAlgebraic ℚ x →
    ∀ c : ℕ, 2 ≤ c → ShiftEventuallyPeriodic c x

-- @@ Proof
/-- Numerators that are congruent modulo a positive denominator define reals with the
same fractional part. -/
theorem fract_eq_of_dvd_sub {A B : ℤ} {n : ℕ} (hn : 0 < n) (h : (n : ℤ) ∣ B - A) :
    Int.fract ((A : ℝ) / (n : ℝ)) = Int.fract ((B : ℝ) / (n : ℝ)) := by
  obtain ⟨k, hk⟩ := h
  have hB : (B : ℝ) = (A : ℝ) + (n : ℝ) * (k : ℝ) := by
    have h2 : B = A + (n : ℤ) * k := by linarith
    have h3 := congrArg (fun z : ℤ => (z : ℝ)) h2
    push_cast at h3
    exact h3
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsplit : ((A : ℝ) + (n : ℝ) * (k : ℝ)) / (n : ℝ) = (A : ℝ) / (n : ℝ) + (k : ℝ) := by
    field_simp
  rw [hB, hsplit]
  exact Int.fract_eq_fract.mpr ⟨-k, by push_cast; ring⟩

/-- A rational number is eventually periodic under the shift in every base. -/
theorem shiftEventuallyPeriodic_rat (c : ℕ) (q : ℚ) :
    ShiftEventuallyPeriodic c (q : ℝ) := by
  have hd : 0 < q.den := q.den_pos
  have : NeZero q.den := ⟨hd.ne'⟩
  have hcast : ∀ m : ℕ,
      (c : ℝ) ^ m * (q : ℝ) = ((((c : ℤ) ^ m * q.num : ℤ)) : ℝ) / ((q.den : ℕ) : ℝ) := by
    intro m
    have hq : (q : ℝ) = (q.num : ℝ) / ((q.den : ℕ) : ℝ) := by
      rw [Rat.cast_def]
    rw [hq]
    push_cast
    ring
  have hdvd : ∀ m₁ m₂ : ℕ,
      ((((c : ℤ) ^ m₁ * q.num : ℤ)) : ZMod q.den) = ((((c : ℤ) ^ m₂ * q.num : ℤ)) : ZMod q.den) →
      ((q.den : ℤ)) ∣ ((c : ℤ) ^ m₂ * q.num - (c : ℤ) ^ m₁ * q.num) := by
    intro m₁ m₂ h
    have h0 : ((((c : ℤ) ^ m₂ * q.num - (c : ℤ) ^ m₁ * q.num : ℤ)) : ZMod q.den) = 0 := by
      push_cast
      push_cast at h
      rw [h]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  obtain ⟨i, j, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun m : ℕ => ((((c : ℤ) ^ m * q.num : ℤ)) : ZMod q.den))
  have heq' : ((((c : ℤ) ^ i * q.num : ℤ)) : ZMod q.den)
      = ((((c : ℤ) ^ j * q.num : ℤ)) : ZMod q.den) := heq
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨i, j, hlt, ?_⟩
    rw [hcast i, hcast j]
    exact fract_eq_of_dvd_sub hd (hdvd i j heq')
  · refine ⟨j, i, hlt, ?_⟩
    rw [hcast j, hcast i]
    exact fract_eq_of_dvd_sub hd (hdvd j i heq'.symm)

theorem main : Hypothesis → Result := by
  intro H b hb x hx halg c _
  rcases H b hb x hx with ⟨q, rfl⟩ | htr
  · exact shiftEventuallyPeriodic_rat c q
  · exact (htr halg).elim

theorem reverse : Result → Hypothesis := by
  intro R b hb x hx
  rcases em (IsAlgebraic ℚ x) with halg | hnalg
  · obtain ⟨i, j, hij, hfr⟩ := R b hb x hx halg b hb
    have hne : (b : ℕ) ^ i ≠ (b : ℕ) ^ j := fun hEq => hij.ne (Nat.pow_right_injective hb hEq)
    have hneR : (b : ℝ) ^ j - (b : ℝ) ^ i ≠ 0 := by
      intro h0
      apply hne
      have h1 : (((b : ℕ) ^ i : ℕ) : ℝ) = (((b : ℕ) ^ j : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h1
    have hfract : (b : ℝ) ^ i * x - ((⌊(b : ℝ) ^ i * x⌋ : ℤ) : ℝ)
        = (b : ℝ) ^ j * x - ((⌊(b : ℝ) ^ j * x⌋ : ℤ) : ℝ) := hfr
    obtain ⟨A, hA⟩ : ∃ A : ℤ, ((b : ℝ) ^ j - (b : ℝ) ^ i) * x = (A : ℝ) :=
      ⟨⌊(b : ℝ) ^ j * x⌋ - ⌊(b : ℝ) ^ i * x⌋, by
        push_cast
        rw [sub_mul]
        linarith⟩
    refine Or.inl ⟨(A : ℚ) / ((b : ℚ) ^ j - (b : ℚ) ^ i), ?_⟩
    have hcast : (((A : ℚ) / ((b : ℚ) ^ j - (b : ℚ) ^ i) : ℚ) : ℝ)
        = (A : ℝ) / ((b : ℝ) ^ j - (b : ℝ) ^ i) := by
      push_cast
      ring
    rw [hcast, eq_div_iff hneR]
    linear_combination hA
  · exact Or.inr hnalg
