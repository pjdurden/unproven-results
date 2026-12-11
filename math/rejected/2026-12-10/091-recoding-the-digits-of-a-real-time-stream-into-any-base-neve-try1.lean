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
/-- Reading a real-time digit stream through any digit recoding `g` into any base
`b' ≥ 2` always gives a rational or transcendental number. -/
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
  ∀ b' : ℕ, 2 ≤ b' → ∀ g : Fin b → Fin b', ∀ y : ℝ,
    HasSum (fun n => ((g (d n) : ℕ) : ℝ) / (b' : ℝ) ^ (n + 1)) y →
    (∃ q : ℚ, y = (q : ℝ)) ∨ Transcendental ℚ y

-- @@ Proof
lemma rt_comp {b b' : ℕ} (d : ℕ → Fin b) (h : RealTimeComputableSeq b d)
    (g : Fin b → Fin b') : RealTimeComputableSeq b' (g ∘ d) := by
  obtain ⟨K, i1, i2, Γ, i3, Λ, i4, σ, i5, M, q₀, v₀, out, c, h0, hs⟩ := h
  exact ⟨K, i1, i2, Γ, i3, Λ, i4, σ, i5, M, q₀, v₀, g ∘ out, c, h0,
    fun n => ⟨(hs n).1, congrArg g (hs n).2⟩⟩

lemma digit_sum_bound (b' : ℕ) (hb' : 2 ≤ b') (e : ℕ → Fin b') (y : ℝ)
    (hy : HasSum (fun n => ((e n : ℕ) : ℝ) / (b' : ℝ) ^ (n + 1)) y) :
    0 ≤ y ∧ y ≤ 1 := by
  have hbR : (2:ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'
  have hb : (0:ℝ) < (b' : ℝ) := by linarith
  have hne : ((b' : ℝ) - 1) / (b' : ℝ) ≠ 0 :=
    div_ne_zero (by linarith : (0:ℝ) < (b' : ℝ) - 1).ne' hb.ne'
  have hgeom : HasSum (fun n : ℕ => ((b' : ℝ) - 1) / (b' : ℝ) ^ (n + 1)) 1 := by
    have h1 : (0:ℝ) ≤ 1 / (b' : ℝ) := by positivity
    have h2 : 1 / (b' : ℝ) < 1 := by rw [div_lt_one hb]; linarith
    have hg := (hasSum_geometric_of_lt_one h1 h2).mul_left (((b' : ℝ) - 1) / (b' : ℝ))
    have hfun : (fun n : ℕ => ((b' : ℝ) - 1) / (b' : ℝ) ^ (n + 1))
        = (fun n : ℕ => ((b' : ℝ) - 1) / (b' : ℝ) * (1 / (b' : ℝ)) ^ n) := by
      funext n
      first
        | ring
        | (rw [div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_succ'])
        | (field_simp; ring)
        | field_simp
    have hval : ((b' : ℝ) - 1) / (b' : ℝ) * (1 - 1 / (b' : ℝ))⁻¹ = 1 := by
      rw [show (1:ℝ) - 1 / (b' : ℝ) = ((b' : ℝ) - 1) / (b' : ℝ) by
        rw [sub_div, div_self hb.ne']]
      exact mul_inv_cancel₀ hne
    rw [hval] at hg
    rw [hfun]
    exact hg
  constructor
  · refine hasSum_le (fun n => ?_) hasSum_zero hy
    show (0:ℝ) ≤ ((e n : ℕ) : ℝ) / (b' : ℝ) ^ (n + 1)
    positivity
  · refine hasSum_le (fun n => ?_) hy hgeom
    show ((e n : ℕ) : ℝ) / (b' : ℝ) ^ (n + 1) ≤ ((b' : ℝ) - 1) / (b' : ℝ) ^ (n + 1)
    have h3 : (e n : ℕ) + 1 ≤ b' := (e n).isLt
    have h4 : ((e n : ℕ) : ℝ) + 1 ≤ (b' : ℝ) := by exact_mod_cast h3
    gcongr
    linarith

theorem main : Hypothesis → Result := by
  intro H b _hb d hd b' hb' g y hy
  have hd' := rt_comp d hd g
  obtain ⟨h0, h1⟩ := digit_sum_bound b' hb' (g ∘ d) y hy
  rcases eq_or_lt_of_le h1 with h | h
  · left
    exact ⟨1, by rw [h]; simp⟩
  · have hf : Int.fract y = y := Int.fract_eq_self.mpr ⟨h0, h⟩
    apply H b' hb' y
    refine ⟨g ∘ d, hd', ?_⟩
    rw [hf]
    exact hy
