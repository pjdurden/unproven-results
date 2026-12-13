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
/-- No zero of zeta in the upper half of the right half plane is carried to another
zero by a rational dilation `s ↦ q s` with `q > 0`, `q ≠ 1`. -/
def Result : Prop :=
  ∀ s : ℂ, 0 < s.re → 0 < s.im → riemannZeta s = 0 →
    ∀ q : ℚ, 0 < q → q ≠ 1 → riemannZeta ((q : ℂ) * s) ≠ 0

-- @@ Proof
theorem zero_re_lt_one (z : ℂ) (hz : riemannZeta z = 0) : z.re < 1 := by
  by_contra hc
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hc) hz

theorem main : Hypothesis → Result := by
  classical
  intro h s hre him hz q hq hq1 hz2
  have hq' : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hre2 : ((q:ℂ) * s).re = (q:ℝ) * s.re := by simp
  have him2 : ((q:ℂ) * s).im = (q:ℝ) * s.im := by simp
  have m1 : s.im ∈ zetaZeroOrdinates :=
    ⟨him, s, hre, zero_re_lt_one s hz, rfl, hz⟩
  have m2 : (q:ℝ) * s.im ∈ zetaZeroOrdinates :=
    ⟨mul_pos hq' him, (q:ℂ) * s, by rw [hre2]; exact mul_pos hq' hre,
      zero_re_lt_one _ hz2, him2, hz2⟩
  have hne : s.im ≠ (q:ℝ) * s.im := by
    intro he
    have h1 : (1:ℝ) * s.im = (q:ℝ) * s.im := by rw [one_mul]; exact he
    have h2 := mul_right_cancel₀ him.ne' h1
    exact hq1 (by exact_mod_cast h2.symm)
  obtain ⟨a, ha⟩ : ∃ a : zetaZeroOrdinates, (a:ℝ) = s.im := ⟨⟨_, m1⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : zetaZeroOrdinates, (b:ℝ) = (q:ℝ) * s.im := ⟨⟨_, m2⟩, rfl⟩
  have hab : a ≠ b := by
    intro e
    have hv : (a:ℝ) = (b:ℝ) := congrArg Subtype.val e
    rw [ha, hb] at hv
    exact hne hv
  have key := (linearIndependent_iff'.mp h) {a, b}
    (fun x => if x = a then q else -1) ?_ b (by simp)
  · rw [if_neg hab.symm] at key
    norm_num at key
  · rw [Finset.sum_pair hab]
    show (if a = a then q else -1) • (a:ℝ) + (if b = a then q else -1) • (b:ℝ) = 0
    rw [if_pos rfl, if_neg hab.symm, ha, hb]
    simp only [Rat.smul_def]
    push_cast
    ring
