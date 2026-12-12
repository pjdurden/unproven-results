-- @@ Hyp
/-- The set of positive ordinates `γ > 0` of the nontrivial zeros of the Riemann zeta
function, meaning zeros `s` in the critical strip `0 < Re s < 1`. Each ordinate is
counted once, as an element of a set. -/
def zetaZeroOrdinates : Set ℝ :=
  {γ : ℝ | 0 < γ ∧ ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ s.im = γ ∧ riemannZeta s = 0}

/-- Linear independence conjecture: the positive ordinates of the nontrivial zeros
of the Riemann zeta function are linearly independent over `ℚ`. -/
def Hypothesis : Prop :=
  LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))

-- @@ Stmt
/-- No positive ordinate of a nontrivial zeta zero is a rational multiple, other than
itself, of another positive ordinate. -/
def Result : Prop :=
  ∀ s t : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → 0 < s.im →
    0 < t.re → t.re < 1 → riemannZeta t = 0 → 0 < t.im →
    ∀ q : ℚ, t.im = (q : ℝ) * s.im → q = 1

-- @@ Proof
theorem main : Hypothesis → Result := by
  classical
  intro h
  unfold Result
  intro s t hs0 hs1 hsz hsim ht0 ht1 htz htim q hq
  by_contra hne
  have hS : s.im ∈ zetaZeroOrdinates := ⟨hsim, s, hs0, hs1, rfl, hsz⟩
  have hT : t.im ∈ zetaZeroOrdinates := ⟨htim, t, ht0, ht1, rfl, htz⟩
  obtain ⟨a, ha⟩ : ∃ a : zetaZeroOrdinates, (a : ℝ) = s.im := ⟨⟨s.im, hS⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : zetaZeroOrdinates, (b : ℝ) = t.im := ⟨⟨t.im, hT⟩, rfl⟩
  have hab : a ≠ b := by
    intro e
    have hst : s.im = t.im := by rw [← ha, ← hb, e]
    apply hne
    have h2 : (q : ℝ) * s.im = 1 * s.im := by
      rw [one_mul, ← hq, hst]
    have h3 : (q : ℝ) = 1 := mul_right_cancel₀ (ne_of_gt hsim) h2
    exact_mod_cast h3
  unfold Hypothesis at h
  have h' := linearIndependent_iff'.mp h
  have key := h' {a, b} (fun x => if x = a then q else -1) (by
      rw [Finset.sum_pair hab]
      rw [if_pos rfl, if_neg (Ne.symm hab)]
      simp only [ha, hb, hq, Rat.smul_def, Rat.cast_neg, Rat.cast_one]
      ring)
    b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  rw [if_neg (Ne.symm hab)] at key
  norm_num at key
