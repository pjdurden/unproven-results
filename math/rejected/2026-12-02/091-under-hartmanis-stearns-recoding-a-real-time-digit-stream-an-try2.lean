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
/-- The real number in `[0, 1]` whose base-`c` digits are the sequence `e`. -/
def recodedValue (c : ℕ) (e : ℕ → Fin c) : ℝ :=
  ∑' n : ℕ, ((e n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)

/-- Recode any real-time base-`b` digit stream by a digit map `f`, then read it in
base `c ≥ 2`: the resulting real is rational or transcendental. -/
def Result : Prop :=
  ∀ b c : ℕ, 2 ≤ c → ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ f : Fin b → Fin c,
      (∃ q : ℚ, recodedValue c (f ∘ d) = (q : ℝ)) ∨
        Transcendental ℚ (recodedValue c (f ∘ d))

-- @@ Proof
theorem relabel {b c : ℕ} {d : ℕ → Fin b} (f : Fin b → Fin c)
    (hd : RealTimeComputableSeq b d) : RealTimeComputableSeq c (f ∘ d) := by
  obtain ⟨K, hK, hD, Γ, hΓ, Λ, hΛ, σ, hσ, M, q₀, v₀, out, cfg, h0, h⟩ := hd
  refine ⟨K, hK, hD, Γ, hΓ, Λ, hΛ, σ, hσ, M, q₀, v₀, f ∘ out, cfg, h0,
    fun n => ⟨(h n).1, ?_⟩⟩
  show f (out (cfg (n + 1)).var) = f (d n)
  rw [(h n).2]

theorem bound_hasSum {c : ℕ} (hc : 2 ≤ c) :
    HasSum (fun n : ℕ => ((c : ℝ) - 1) / (c : ℝ) ^ (n + 1)) 1 := by
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hc0 : (c : ℝ) ≠ 0 := hcpos.ne'
  have hc1 : (c : ℝ) - 1 ≠ 0 := (show (0 : ℝ) < (c : ℝ) - 1 by linarith).ne'
  have hr1 : 1 / (c : ℝ) < 1 := by
    rw [div_lt_one hcpos]; linarith
  have hgeo := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (c : ℝ)) hr1
  have hm := hgeo.mul_left (((c : ℝ) - 1) / c)
  have hval : ((c : ℝ) - 1) / c * (1 - 1 / (c : ℝ))⁻¹ = 1 := by
    rw [show (1 : ℝ) - 1 / c = ((c : ℝ) - 1) / c by
      first | field_simp | (field_simp; ring)]
    exact mul_inv_cancel₀ (div_ne_zero hc1 hc0)
  rw [hval] at hm
  convert hm using 1
  funext n
  first | ring | (field_simp; ring) | field_simp

theorem main : Hypothesis → Result := by
  intro hyp b c hc d hd f
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hnn : ∀ n : ℕ, 0 ≤ (((f ∘ d) n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1) :=
    fun n => by positivity
  have hle : ∀ n : ℕ, (((f ∘ d) n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)
      ≤ ((c : ℝ) - 1) / (c : ℝ) ^ (n + 1) := by
    intro n
    have h1 : ((f ∘ d) n : ℕ) + 1 ≤ c := ((f ∘ d) n).isLt
    have h2 : (((f ∘ d) n : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast h1
    have h3 : (((f ∘ d) n : ℕ) : ℝ) ≤ (c : ℝ) - 1 := by linarith
    gcongr
  have H := bound_hasSum hc
  have hsum : Summable (fun n : ℕ => (((f ∘ d) n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le hnn hle H.summable
  have hv : HasSum (fun n : ℕ => (((f ∘ d) n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1))
      (recodedValue c (f ∘ d)) := hsum.hasSum
  have hv1 : recodedValue c (f ∘ d) ≤ 1 := hasSum_le hle hv H
  have hv0 : 0 ≤ recodedValue c (f ∘ d) := hasSum_le hnn hasSum_zero hv
  rcases hv1.lt_or_eq with hlt | heq
  · have hfr : Int.fract (recodedValue c (f ∘ d)) = recodedValue c (f ∘ d) :=
      Int.fract_eq_self.2 ⟨hv0, hlt⟩
    exact hyp c hc _ ⟨f ∘ d, relabel f hd, by rw [hfr]; exact hv⟩
  · left
    exact ⟨1, by rw [heq]; simp⟩
