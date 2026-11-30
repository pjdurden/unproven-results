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
  ∀ b c : ℕ, 2 ≤ c → ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ f : Fin b → Fin c, ∀ x : ℝ,
      HasSum (fun n => ((f (d n) : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)) x →
        (∃ q : ℚ, x = (q : ℝ)) ∨ Transcendental ℚ x

-- @@ Proof
theorem rt_map {b c : ℕ} (d : ℕ → Fin b) (f : Fin b → Fin c)
    (h : RealTimeComputableSeq b d) :
    RealTimeComputableSeq c (fun n => f (d n)) := by
  obtain ⟨K, iK, dK, Γ, iΓ, Λ, iΛ, σ, iσ, M, q₀, v₀, out, c', h0, hs⟩ := h
  exact ⟨K, iK, dK, Γ, iΓ, Λ, iΛ, σ, iσ, M, q₀, v₀, fun s => f (out s), c', h0,
    fun n => ⟨(hs n).1, congrArg f (hs n).2⟩⟩

theorem hasSum_top (c : ℕ) (hc : 2 ≤ c) :
    HasSum (fun n : ℕ => ((c : ℝ) - 1) / (c : ℝ) ^ (n + 1)) 1 := by
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hpos : (0 : ℝ) < c := by linarith
  have h1 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
  have h2 : 1 / (c : ℝ) < 1 := by
    rw [div_lt_one hpos]
    linarith
  have hg := (hasSum_geometric_of_lt_one h1 h2).mul_left (((c : ℝ) - 1) / c)
  have hne : ((c : ℝ) - 1) / c ≠ 0 := by
    have : (0 : ℝ) < ((c : ℝ) - 1) / c := div_pos (by linarith) hpos
    exact this.ne'
  have e0 : (1 - 1 / (c : ℝ)) = ((c : ℝ) - 1) / c := by
    rw [sub_div, div_self hpos.ne']
  have e1 : ((c : ℝ) - 1) / c * (1 - 1 / (c : ℝ))⁻¹ = 1 := by
    rw [e0]
    exact mul_inv_cancel₀ hne
  rw [e1] at hg
  have hf : (fun n : ℕ => ((c : ℝ) - 1) / (c : ℝ) ^ (n + 1))
      = fun n : ℕ => ((c : ℝ) - 1) / c * (1 / (c : ℝ)) ^ n := by
    funext n
    rw [one_div_pow, div_mul_div_comm, mul_one, ← pow_succ']
  rw [hf]
  exact hg

theorem main : Hypothesis → Result := by
  intro H b c hc d hd f x hx
  have hnn : 0 ≤ x := by
    refine hasSum_le (fun n => ?_) hasSum_zero hx
    show (0 : ℝ) ≤ _
    positivity
  have hle : x ≤ 1 := by
    refine hasSum_le (fun n => ?_) hx (hasSum_top c hc)
    show ((f (d n) : ℕ) : ℝ) / (c : ℝ) ^ (n + 1) ≤ ((c : ℝ) - 1) / (c : ℝ) ^ (n + 1)
    have h2 : (f (d n) : ℕ) + 1 ≤ c := Nat.succ_le_of_lt (f (d n)).isLt
    have h3 : ((f (d n) : ℕ) : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast h2
    gcongr
    linarith
  rcases hle.lt_or_eq with hlt | heq
  · apply H c hc x
    refine ⟨fun n => f (d n), rt_map d f hd, ?_⟩
    rw [Int.fract_eq_self.mpr ⟨hnn, hlt⟩]
    exact hx
  · left
    exact ⟨1, by rw [heq]; simp⟩
