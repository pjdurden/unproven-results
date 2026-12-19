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
/-- Any two distinct zeta-zero ordinates give oscillations `cos (a t)` and `cos (b t)`
that can be brought arbitrarily close to full destructive interference. -/
def Result : Prop :=
  ∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates, a ≠ b →
    ∀ ε > 0, ∃ t : ℝ, Real.cos (a * t) + Real.cos (b * t) < -2 + ε

-- @@ Proof
theorem irr_ratio (H : Hypothesis) {a b : ℝ} (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hab : a ≠ b) : Irrational (a / b) := by
  have H' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := H
  have hb0 : b ≠ 0 := ne_of_gt hb.1
  rintro ⟨q, hq⟩
  have hq' : a = (q : ℝ) * b := by
    rw [hq]
    field_simp
  have hxy : (⟨a, ha⟩ : zetaZeroOrdinates) ≠ ⟨b, hb⟩ := by
    intro h
    exact hab (congrArg Subtype.val h)
  have hsum : ∑ i ∈ ({⟨a, ha⟩, ⟨b, hb⟩} : Finset zetaZeroOrdinates),
      (fun i : zetaZeroOrdinates =>
        if i = ⟨a, ha⟩ then (1 : ℚ) else if i = ⟨b, hb⟩ then -q else 0) i
        • (i : ℝ) = 0 := by
    rw [Finset.sum_pair hxy]
    simp [hab, Ne.symm hab, Rat.smul_def]
    linear_combination hq'
  have h0 := (linearIndependent_iff'.mp H') ({⟨a, ha⟩, ⟨b, hb⟩} : Finset zetaZeroOrdinates)
    _ hsum ⟨a, ha⟩ (Finset.mem_insert_self _ _)
  simp at h0

theorem cos_bound (w ε : ℝ) (hε : 0 < ε) (hw : |w| < min 1 (ε / Real.pi ^ 2)) :
    -Real.cos (Real.pi * w) < -1 + ε := by
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hu1 : |w| < 1 := lt_of_lt_of_le hw (min_le_left _ _)
  have hu2 : |w| < ε / Real.pi ^ 2 := lt_of_lt_of_le hw (min_le_right _ _)
  have hsq : w ^ 2 ≤ |w| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg w, hu1, mul_nonneg (abs_nonneg w) (sub_nonneg.mpr hu1.le)]
  have h1 : Real.pi ^ 2 * w ^ 2 ≤ Real.pi ^ 2 * |w| :=
    mul_le_mul_of_nonneg_left hsq hpi.le
  have h2 : Real.pi ^ 2 * |w| < Real.pi ^ 2 * (ε / Real.pi ^ 2) :=
    mul_lt_mul_of_pos_left hu2 hpi
  have h3 : Real.pi ^ 2 * (ε / Real.pi ^ 2) = ε := by
    field_simp [Real.pi_ne_zero]
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * w)
  have h4 : (Real.pi * w) ^ 2 = Real.pi ^ 2 * w ^ 2 := by ring
  rw [h4] at hc
  linarith

theorem destructive (H : Hypothesis) {a b : ℝ} (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hab : a ≠ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, Real.cos (a * t) + Real.cos (b * t) < -2 + ε := by
  have hb0 : b ≠ 0 := ne_of_gt hb.1
  have hirr : Irrational (a / b) := irr_ratio H ha hb hab
  have hirr2 : Irrational (2 * (a / b) / 2) := by
    have e : 2 * (a / b) / 2 = a / b := by ring
    rw [e]
    exact hirr
  have hd : Dense (AddSubgroup.closure {2 * (a / b), (2 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hirr2
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hδ : 0 < min 1 (ε / Real.pi ^ 2) := lt_min zero_lt_one (div_pos hε hpi)
  obtain ⟨z, hzS, hdist⟩ := Metric.mem_closure_iff.mp (hd (1 - a / b)) _ hδ
  obtain ⟨n, m, hz⟩ := AddSubgroup.mem_closure_pair.mp hzS
  refine ⟨(2 * (n : ℝ) + 1) * Real.pi / b, ?_⟩
  have hbt : b * ((2 * (n : ℝ) + 1) * Real.pi / b)
      = Real.pi + (n : ℝ) * (2 * Real.pi) := by
    first
    | (field_simp; ring)
    | field_simp
  have hat : a * ((2 * (n : ℝ) + 1) * Real.pi / b)
      = (Real.pi * (z - (1 - a / b)) + Real.pi) + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← hz]
    simp only [zsmul_eq_mul]
    push_cast
    first
    | (field_simp; ring)
    | field_simp
  rw [hbt, hat, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
    Real.cos_add_pi, Real.cos_pi]
  have hw : |z - (1 - a / b)| < min 1 (ε / Real.pi ^ 2) := by
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact hdist
  have key := cos_bound (z - (1 - a / b)) ε hε hw
  linarith

theorem main : Hypothesis → Result := by
  intro H a ha b hb hab ε hε
  exact destructive H ha hb hab ε hε
