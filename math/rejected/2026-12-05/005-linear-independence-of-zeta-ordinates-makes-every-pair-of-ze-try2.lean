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
/-- For any two distinct positive ordinates of nontrivial zeta zeros, the phase pair
`(γ₁ t, γ₂ t)` approaches every point of the torus: the first phase can be hit exactly
and the second approximated to within any `ε`. -/
def Result : Prop :=
  ∀ γ₁ ∈ zetaZeroOrdinates, ∀ γ₂ ∈ zetaZeroOrdinates, γ₁ ≠ γ₂ →
    ∀ θ₁ θ₂ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ,
      Real.cos (γ₁ * t - θ₁) = 1 ∧ 1 - ε < Real.cos (γ₂ * t - θ₂)

-- @@ Proof
lemma mul_div_self_ne {a x : ℝ} (ha : a ≠ 0) : a * (x / a) = x := by
  field_simp

theorem no_rel (hH : Hypothesis) {a b : ℝ} (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hab : a ≠ b) (q p : ℤ) (hq : q ≠ 0) :
    (q : ℝ) * b ≠ p * a := by
  classical
  intro h
  have hne : (⟨a, ha⟩ : zetaZeroOrdinates) ≠ ⟨b, hb⟩ :=
    fun h' => hab (congrArg Subtype.val h')
  let g : zetaZeroOrdinates → ℚ := fun i => if i = ⟨a, ha⟩ then (p : ℚ) else -(q : ℚ)
  have hga : g ⟨a, ha⟩ = (p : ℚ) := by
    show (if (⟨a, ha⟩ : zetaZeroOrdinates) = ⟨a, ha⟩ then (p : ℚ) else -(q : ℚ)) = (p : ℚ)
    exact if_pos rfl
  have hgb : g ⟨b, hb⟩ = -(q : ℚ) := by
    show (if (⟨b, hb⟩ : zetaZeroOrdinates) = ⟨a, ha⟩ then (p : ℚ) else -(q : ℚ)) = -(q : ℚ)
    exact if_neg hne.symm
  have hsum : ∑ i ∈ ({⟨a, ha⟩, ⟨b, hb⟩} : Finset zetaZeroOrdinates), g i • (i : ℝ) = 0 := by
    rw [Finset.sum_pair hne, hga, hgb]
    simp only [Rat.smul_def, Rat.cast_neg, Rat.cast_intCast]
    linear_combination -h
  have h0 := linearIndependent_iff'.mp hH _ g hsum ⟨b, hb⟩ (by simp)
  rw [hgb] at h0
  have h1 : (q : ℚ) = 0 := neg_eq_zero.mp h0
  exact hq (by exact_mod_cast h1)

theorem key (β x δ : ℝ) (hδ : 0 < δ)
    (hβ : ∀ q p : ℤ, 0 < q → (q : ℝ) * β - p ≠ 0) :
    ∃ k m : ℤ, |(k : ℝ) * β - m - x| < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnpos : 0 < n := by
    have h0 : (0 : ℝ) < 1 / δ := by positivity
    exact_mod_cast h0.trans hn
  obtain ⟨p, q, hq, -, hpq⟩ := Real.exists_int_int_abs_mul_sub_le β hnpos
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (q : ℝ) * β - p := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by rw [he]; exact hβ q p hq
  have hepos : 0 < |e| := abs_pos.mpr he0
  have hesmall : |e| < δ := by
    rw [he]
    refine lt_of_le_of_lt hpq ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn
    nlinarith
  have hxe : e * (x / e) = x := mul_div_self_ne he0
  refine ⟨⌊x / e⌋ * q, ⌊x / e⌋ * p, ?_⟩
  have h1 := Int.floor_le (x / e)
  have h2 := Int.lt_floor_add_one (x / e)
  have hrw : ((⌊x / e⌋ * q : ℤ) : ℝ) * β - ((⌊x / e⌋ * p : ℤ) : ℝ) - x
      = -(e * (x / e - ⌊x / e⌋)) := by
    rw [mul_sub, hxe, he]
    push_cast
    ring
  rw [hrw, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
  have h3 : x / e - ⌊x / e⌋ < 1 := by linarith
  calc |e| * (x / e - ⌊x / e⌋) < |e| * 1 := mul_lt_mul_of_pos_left h3 hepos
    _ = |e| := mul_one _
    _ < δ := hesmall

theorem main : Hypothesis → Result := by
  intro hH γ₁ h₁ γ₂ h₂ hne θ₁ θ₂ ε hε
  have ha : 0 < γ₁ := h₁.1
  have ha0 : γ₁ ≠ 0 := ha.ne'
  have hβ : ∀ q p : ℤ, 0 < q → (q : ℝ) * (γ₂ / γ₁) - p ≠ 0 := by
    intro q p hq h
    apply no_rel hH h₁ h₂ hne q p hq.ne'
    have h' : (q : ℝ) * (γ₂ / γ₁) = p := by linarith
    have e1 : (q : ℝ) * γ₂ = (q : ℝ) * (γ₂ / γ₁) * γ₁ := by
      rw [mul_assoc, mul_comm (γ₂ / γ₁) γ₁, mul_div_self_ne ha0]
    rw [e1, h']
  obtain ⟨k, m, hkm⟩ := key (γ₂ / γ₁) ((θ₂ - θ₁ * (γ₂ / γ₁)) / (2 * Real.pi)) (ε / 8)
    (by positivity) hβ
  refine ⟨(θ₁ + k * (2 * Real.pi)) / γ₁, ?_, ?_⟩
  · have h0 : γ₁ * ((θ₁ + k * (2 * Real.pi)) / γ₁) - θ₁ = k * (2 * Real.pi) := by
      rw [mul_div_self_ne ha0]
      ring
    rw [h0]
    exact Real.cos_int_mul_two_pi k
  · have hx : 2 * Real.pi * ((θ₂ - θ₁ * (γ₂ / γ₁)) / (2 * Real.pi))
        = θ₂ - θ₁ * (γ₂ / γ₁) := mul_div_self_ne (by positivity)
    have hu : γ₂ * ((θ₁ + k * (2 * Real.pi)) / γ₁) - θ₂ - (m * (2 * Real.pi))
        = 2 * Real.pi * ((k : ℝ) * (γ₂ / γ₁) - m
            - (θ₂ - θ₁ * (γ₂ / γ₁)) / (2 * Real.pi)) := by
      rw [mul_sub, hx]
      ring
    have hcos := Real.abs_cos_sub_cos_le
      (γ₂ * ((θ₁ + k * (2 * Real.pi)) / γ₁) - θ₂) (m * (2 * Real.pi))
    rw [Real.cos_int_mul_two_pi, hu, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hcos
    have h4 : Real.pi ≤ 4 := Real.pi_le_four
    have hlt : 2 * Real.pi * |(k : ℝ) * (γ₂ / γ₁) - m
        - (θ₂ - θ₁ * (γ₂ / γ₁)) / (2 * Real.pi)| < 2 * Real.pi * (ε / 8) :=
      mul_lt_mul_of_pos_left hkm (by positivity)
    have hs := (abs_le.mp hcos).1
    have h5 : 2 * Real.pi * (ε / 8) ≤ ε := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h4) hε.le]
    linarith
