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
/-- For two nontrivial zeta zeros with distinct positive ordinates `γ, δ`, the two-wave sum
`cos (γ x) + cos (δ x)` never equals `-2` but comes arbitrarily close to `-2`. -/
def Result : Prop :=
  ∀ s t : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → 0 < s.im →
    0 < t.re → t.re < 1 → riemannZeta t = 0 → 0 < t.im → s.im ≠ t.im →
    (∀ x : ℝ, Real.cos (s.im * x) + Real.cos (t.im * x) ≠ -2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x : ℝ, Real.cos (s.im * x) + Real.cos (t.im * x) < -2 + ε)

-- @@ Proof
theorem ratio_irr (hH : Hypothesis) {γ δ : ℝ} (hγ : γ ∈ zetaZeroOrdinates)
    (hδ : δ ∈ zetaZeroOrdinates) (hne : γ ≠ δ) (q : ℚ) : δ ≠ (q : ℝ) * γ := by
  intro hq
  let a : zetaZeroOrdinates := ⟨γ, hγ⟩
  let b : zetaZeroOrdinates := ⟨δ, hδ⟩
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have hba : b ≠ a := fun h => hne (congrArg Subtype.val h).symm
  have key := (linearIndependent_iff'.1 hH) {a, b}
    (fun i => if i = a then q else -1) ?_ b (by simp)
  · rw [if_neg hba] at key
    norm_num at key
  · rw [Finset.sum_pair hab]
    show (if a = a then q else -1) • (a : ℝ) + (if b = a then q else -1) • (b : ℝ) = 0
    rw [if_pos (rfl : a = a), if_neg hba]
    show q • γ + (-1 : ℚ) • δ = 0
    rw [hq]
    first
      | (simp only [Rat.smul_def]; push_cast; ring)
      | (simp only [qsmul_eq_mul]; push_cast; ring)

theorem never_neg_two {γ δ : ℝ} (hirr : ∀ q : ℚ, δ ≠ (q : ℝ) * γ) (x : ℝ) :
    Real.cos (γ * x) + Real.cos (δ * x) ≠ -2 := by
  intro h
  have h1 : Real.cos (γ * x) = -1 := by
    linarith [Real.neg_one_le_cos (γ * x), Real.neg_one_le_cos (δ * x)]
  have h2 : Real.cos (δ * x) = -1 := by
    linarith [Real.neg_one_le_cos (γ * x), Real.neg_one_le_cos (δ * x)]
  have e1 : Real.cos (γ * x + Real.pi) = 1 := by
    rw [Real.cos_add_pi, h1]; norm_num
  have e2 : Real.cos (δ * x + Real.pi) = 1 := by
    rw [Real.cos_add_pi, h2]; norm_num
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 e1
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 e2
  have hne : (2 * (n : ℝ) - 1) ≠ 0 := by
    have : (2 * n - 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  apply hirr ((2 * (k : ℚ) - 1) / (2 * (n : ℚ) - 1))
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  apply mul_right_cancel₀ Real.pi_ne_zero
  linear_combination δ * hn - γ * hk

theorem approach {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hirr : ∀ q : ℚ, δ ≠ (q : ℝ) * γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, Real.cos (γ * x) + Real.cos (δ * x) < -2 + ε := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hirrPQ : Irrational ((2 * Real.pi / γ) / (2 * Real.pi / δ)) := by
    rintro ⟨q, hq⟩
    apply hirr q
    have hr : (2 * Real.pi / γ) / (2 * Real.pi / δ) = δ / γ := by
      field_simp <;> ring
    rw [hr] at hq
    rw [hq, div_mul_cancel₀ _ hγ0]
  have hD := dense_addSubgroupClosure_pair_iff.2 hirrPQ
  have hη : 0 < min 1 ε / γ := div_pos (lt_min one_pos hε) hγ
  obtain ⟨h, hmem, hdist⟩ :=
    Metric.mem_closure_iff.1 (hD (Real.pi / γ - Real.pi / δ)) (min 1 ε / γ) hη
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hmem
  rw [zsmul_eq_mul, zsmul_eq_mul] at hmn
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = h - (Real.pi / γ - Real.pi / δ) := ⟨_, rfl⟩
  rw [Real.dist_eq, abs_sub_comm, ← he_def] at hdist
  refine ⟨Real.pi / δ + (n : ℝ) * (2 * Real.pi / δ), ?_⟩
  have hcosδ : Real.cos (δ * (Real.pi / δ + (n : ℝ) * (2 * Real.pi / δ))) = -1 := by
    have hh : δ * (Real.pi / δ + (n : ℝ) * (2 * Real.pi / δ))
        = Real.pi + (n : ℝ) * (2 * Real.pi) := by
      field_simp <;> ring
    rw [hh, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hx : Real.pi / δ + (n : ℝ) * (2 * Real.pi / δ)
      = e + Real.pi / γ - (m : ℝ) * (2 * Real.pi / γ) := by
    linarith [hmn, he_def]
  have hcosγ : Real.cos (γ * (Real.pi / δ + (n : ℝ) * (2 * Real.pi / δ)))
      = -Real.cos (γ * e) := by
    have hh : γ * (Real.pi / δ + (n : ℝ) * (2 * Real.pi / δ))
        = (γ * e + Real.pi) + (((-m : ℤ)) : ℝ) * (2 * Real.pi) := by
      rw [hx]
      push_cast
      field_simp <;> ring
    rw [hh, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  rw [hcosγ, hcosδ]
  have hc : 1 - (γ * e) ^ 2 / 2 ≤ Real.cos (γ * e) := by
    first
      | exact Real.one_sub_sq_div_two_le_cos
      | exact Real.one_sub_sq_div_two_le_cos _
  have hw0 : 0 ≤ γ * |e| := by positivity
  have hw : γ * |e| < min 1 ε := by
    have := (lt_div_iff₀ hγ).1 hdist
    linarith
  have h1 : γ * |e| < 1 := lt_of_lt_of_le hw (min_le_left _ _)
  have h2 : γ * |e| < ε := lt_of_lt_of_le hw (min_le_right _ _)
  have hsq : (γ * e) ^ 2 = (γ * |e|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  nlinarith [mul_nonneg hw0 (sub_nonneg.2 h1.le)]

theorem main : Hypothesis → Result := by
  intro hH s t hs0 hs1 hs hsi ht0 ht1 ht hti hne
  have hγ : s.im ∈ zetaZeroOrdinates := ⟨hsi, s, hs0, hs1, rfl, hs⟩
  have hδ : t.im ∈ zetaZeroOrdinates := ⟨hti, t, ht0, ht1, rfl, ht⟩
  have hirr := ratio_irr hH hγ hδ hne
  exact ⟨never_neg_two hirr, fun ε hε => approach hsi hti hirr ε hε⟩
