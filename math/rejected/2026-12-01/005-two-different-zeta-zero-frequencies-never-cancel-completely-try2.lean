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
def Result : Prop :=
  ∀ a b : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → a ≠ b →
    (∀ t : ℝ, -2 < Real.cos (a * t) + Real.cos (b * t)) ∧
    (∀ ε > 0, ∃ t : ℝ, Real.cos (a * t) + Real.cos (b * t) < -2 + ε) ∧
    (∀ t : ℝ, Real.cos (a * t) + Real.cos (b * t) = 2 → t = 0)

-- @@ Proof
open Real

lemma ord_pos {a : ℝ} (ha : a ∈ zetaZeroOrdinates) : 0 < a := by
  simp only [zetaZeroOrdinates, Set.mem_setOf_eq] at ha
  exact ha.1

lemma pair_li (h : Hypothesis) {a b : ℝ} (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hab : a ≠ b) : LinearIndependent ℚ ![a, b] := by
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  have hinj : Function.Injective
      (![⟨a, ha⟩, ⟨b, hb⟩] : Fin 2 → zetaZeroOrdinates) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h2 := h'.comp _ hinj
  have e : ((fun γ : zetaZeroOrdinates => (γ : ℝ)) ∘
      (![⟨a, ha⟩, ⟨b, hb⟩] : Fin 2 → zetaZeroOrdinates)) = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h2

lemma ratio_ne (h : Hypothesis) {a b : ℝ} (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hab : a ≠ b) (q : ℚ) : b ≠ (q : ℝ) * a := by
  intro hq
  have key := (LinearIndependent.pair_iff.mp (pair_li h ha hb hab)) q (-1)
    (by rw [Rat.smul_def, neg_smul, one_smul, hq]; ring)
  norm_num at key

lemma irr_ratio (h : Hypothesis) {a b : ℝ} (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hab : a ≠ b) : Irrational (b / a) := by
  have hapos : 0 < a := ord_pos ha
  rintro ⟨q, hq⟩
  exact ratio_ne h ha hb hab q ((eq_div_iff hapos.ne').mp hq).symm

theorem main : Hypothesis → Result := by
  intro h a b ha hb hab
  have ha0 : a ≠ 0 := (ord_pos ha).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro t
    by_contra hneg
    push_neg at hneg
    have h1 := Real.neg_one_le_cos (a * t)
    have h2 := Real.neg_one_le_cos (b * t)
    have ca : Real.cos (a * t) = -1 := by linarith
    have cb : Real.cos (b * t) = -1 := by linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (a * t + Real.pi)).mp
      (by simp [Real.cos_add_pi, ca])
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (b * t + Real.pi)).mp
      (by simp [Real.cos_add_pi, cb])
    have hne : (2 * (n : ℝ) - 1) ≠ 0 := by
      intro h0
      have h0' : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h0
      omega
    apply ratio_ne h ha hb hab ((2 * m - 1) / (2 * n - 1) : ℚ)
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    apply mul_right_cancel₀ Real.pi_ne_zero
    linear_combination b * hn - a * hm
  · intro ε hε
    obtain ⟨η, hη, hcos⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_cos.continuousAt : ContinuousAt Real.cos 0) ε hε
    have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
    have hδ : 0 < η / (2 * Real.pi) := div_pos hη hpi2
    have hirr : Irrational (b / a) := irr_ratio h ha hb hab
    have hd : Dense ((AddSubgroup.closure {b / a, (1 : ℝ)}) : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.mpr
        (by first
          | (rw [div_one]; exact hirr)
          | (rw [one_div]; exact hirr.inv))
    obtain ⟨z, hz1, hz2⟩ := Metric.dense_iff.mp hd ((1 - b / a) / 2) _ hδ
    obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.mp hz2
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hmn
    subst hmn
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (m : ℝ) * (b / a) + n - (1 - b / a) / 2 :=
      ⟨_, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, ← hy] at hz1
    have hat : a * ((2 * m + 1) * Real.pi / a)
        = Real.pi + (m : ℝ) * (2 * Real.pi) := by
      field_simp
      ring
    have hbt : b * ((2 * m + 1) * Real.pi / a)
        = 2 * Real.pi * y + Real.pi + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hy]
      push_cast
      field_simp
      ring
    have hca : Real.cos (a * ((2 * m + 1) * Real.pi / a)) = -1 := by
      rw [hat, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    have hcb : Real.cos (b * ((2 * m + 1) * Real.pi / a))
        = -Real.cos (2 * Real.pi * y) := by
      rw [hbt, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have hyl : |2 * Real.pi * y| < η := by
      rw [abs_mul, abs_of_pos hpi2]
      have h3 := mul_lt_mul_of_pos_left hz1 hpi2
      have e : 2 * Real.pi * (η / (2 * Real.pi)) = η := by field_simp
      linarith
    have hc := hcos (show dist (2 * Real.pi * y) 0 < η by
      rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq, Real.cos_zero] at hc
    have hc' := (abs_lt.mp hc).1
    refine ⟨(2 * m + 1) * Real.pi / a, ?_⟩
    rw [hca, hcb]
    linarith
  · intro t ht
    by_contra ht0
    have h1 := Real.cos_le_one (a * t)
    have h2 := Real.cos_le_one (b * t)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (a * t)).mp (by linarith)
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (b * t)).mp (by linarith)
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hn
      rcases mul_eq_zero.mp hn.symm with h3 | h3
      · exact ha0 h3
      · exact ht0 h3
    apply ratio_ne h ha hb hab ((m : ℚ) / n)
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hn0]
    apply mul_right_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity)
    linear_combination b * hn - a * hm
