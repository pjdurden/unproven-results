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
/-- No superposition of two pure tones at distinct zeta-zero frequencies, with any nonzero
amplitudes and any phases, has a nonzero period. -/
def Result : Prop :=
  ∀ γ₁ ∈ zetaZeroOrdinates, ∀ γ₂ ∈ zetaZeroOrdinates, γ₁ ≠ γ₂ →
    ∀ a b φ ψ : ℝ, a ≠ 0 → b ≠ 0 → ∀ T : ℝ,
      (∀ t : ℝ, a * Real.cos (γ₁ * (t + T) + φ) + b * Real.cos (γ₂ * (t + T) + ψ)
          = a * Real.cos (γ₁ * t + φ) + b * Real.cos (γ₂ * t + ψ)) →
      T = 0

-- @@ Proof
lemma pair_rel (h : Hypothesis) {x y : ℝ} (hx : x ∈ zetaZeroOrdinates)
    (hy : y ∈ zetaZeroOrdinates) (hxy : x ≠ y) (m n : ℤ)
    (hmn : (m : ℝ) * x = (n : ℝ) * y) : m = 0 ∧ n = 0 := by
  let f : Fin 2 → zetaZeroOrdinates := ![⟨x, hx⟩, ⟨y, hy⟩]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy (by simpa [f] using congrArg Subtype.val hij)).elim
    · exact (hxy (by simpa [f] using (congrArg Subtype.val hij).symm)).elim
    · rfl
  have h3 : LinearIndependent ℚ ![x, y] := by
    have h4 := (show LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) from h).comp f hf
    convert h4 using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.mp h3 (m : ℚ) (-(n : ℚ)) (by
    rw [Rat.smul_def, Rat.smul_def]
    push_cast
    linear_combination hmn)
  refine ⟨by exact_mod_cast hs, ?_⟩
  have : (n : ℚ) = 0 := by linarith
  exact_mod_cast this

def toneDiff (γ a φ T t : ℝ) : ℝ :=
  a * Real.cos (γ * (t + T) + φ) - a * Real.cos (γ * t + φ)

lemma shift_id (γ a φ T t s : ℝ) :
    toneDiff γ a φ T (t + s) + toneDiff γ a φ T (t - s)
      = 2 * Real.cos (γ * s) * toneDiff γ a φ T t := by
  unfold toneDiff
  have e1 : γ * ((t + s) + T) + φ = (γ * (t + T) + φ) + γ * s := by ring
  have e2 : γ * (t + s) + φ = (γ * t + φ) + γ * s := by ring
  have e3 : γ * ((t - s) + T) + φ = (γ * (t + T) + φ) - γ * s := by ring
  have e4 : γ * (t - s) + φ = (γ * t + φ) - γ * s := by ring
  rw [e1, e2, e3, e4, Real.cos_add (γ * (t + T) + φ), Real.cos_add (γ * t + φ),
    Real.cos_sub (γ * (t + T) + φ), Real.cos_sub (γ * t + φ)]
  ring

lemma cos_one_of_toneDiff (γ a φ T : ℝ) (hγ : γ ≠ 0) (ha : a ≠ 0)
    (h : ∀ t, toneDiff γ a φ T t = 0) : Real.cos (γ * T) = 1 := by
  have h0 := h (-φ / γ)
  unfold toneDiff at h0
  have hd : γ * (-φ / γ) = -φ := by
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hγ])
    | field_simp
  have e1 : γ * (-φ / γ + T) + φ = γ * T := by linear_combination hd
  have e2 : γ * (-φ / γ) + φ = 0 := by linear_combination hd
  rw [e1, e2, Real.cos_zero] at h0
  have h5 : a * (Real.cos (γ * T) - 1) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact absurd h6 ha
  · linarith

theorem main : Hypothesis → Result := by
  intro h γ₁ h₁ γ₂ h₂ hne a b φ ψ ha hb T hper
  have hγ₁ : γ₁ ≠ 0 := ne_of_gt h₁.1
  have hγ₂ : γ₂ ≠ 0 := ne_of_gt h₂.1
  have hsum : ∀ t, toneDiff γ₁ a φ T t + toneDiff γ₂ b ψ T t = 0 := by
    intro t
    have := hper t
    unfold toneDiff
    linarith
  have key : ∀ s t, (Real.cos (γ₁ * s) - Real.cos (γ₂ * s)) * toneDiff γ₁ a φ T t = 0 := by
    intro s t
    have h1 := hsum (t + s)
    have h2 := hsum (t - s)
    have h3 := hsum t
    have i1 := shift_id γ₁ a φ T t s
    have i2 := shift_id γ₂ b ψ T t s
    linear_combination (1/2 : ℝ) * h1 + (1/2 : ℝ) * h2 - (1/2 : ℝ) * i1 - (1/2 : ℝ) * i2
      - Real.cos (γ₂ * s) * h3
  obtain ⟨s₀, hs₀⟩ : ∃ s, Real.cos (γ₁ * s) ≠ Real.cos (γ₂ * s) := by
    by_contra hcon
    push_neg at hcon
    have e : γ₁ * (2 * Real.pi / γ₁) = 2 * Real.pi := by
      first
      | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hγ₁])
      | field_simp
    have hc := hcon (2 * Real.pi / γ₁)
    rw [e, Real.cos_two_pi] at hc
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc.symm
    have hmul : γ₂ * (2 * Real.pi / γ₁) * γ₁ = γ₂ * (2 * Real.pi) := by
      first
      | (rw [mul_assoc, div_mul_cancel₀ _ hγ₁])
      | field_simp
    have h' : ((n : ℝ) * γ₁ - 1 * γ₂) * (2 * Real.pi) = 0 := by
      have h7 : ((n : ℝ) * (2 * Real.pi)) * γ₁ = γ₂ * (2 * Real.pi) := by rw [hn, hmul]
      linear_combination h7
    rcases mul_eq_zero.mp h' with h'' | h''
    · have h8 := (pair_rel h h₁ h₂ hne n 1 (by push_cast; linear_combination h'')).2
      exact one_ne_zero h8
    · linarith [Real.pi_pos]
  have hD1 : ∀ t, toneDiff γ₁ a φ T t = 0 := fun t =>
    (mul_eq_zero.mp (key s₀ t)).resolve_left (sub_ne_zero.mpr hs₀)
  have hD2 : ∀ t, toneDiff γ₂ b ψ T t = 0 := fun t => by linarith [hsum t, hD1 t]
  have c1 := cos_one_of_toneDiff γ₁ a φ T hγ₁ ha hD1
  have c2 := cos_one_of_toneDiff γ₂ b ψ T hγ₂ hb hD2
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp c1
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp c2
  have h' : ((m : ℝ) * γ₁ - (n : ℝ) * γ₂) * (2 * Real.pi) = 0 := by
    linear_combination γ₁ * hm - γ₂ * hn
  rcases mul_eq_zero.mp h' with h'' | h''
  · obtain ⟨-, hn0⟩ := pair_rel h h₁ h₂ hne m n (by linear_combination h'')
    subst hn0
    have h0 : γ₁ * T = 0 := by rw [← hn]; simp
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact absurd h3 hγ₁
    · exact h3
  · linarith [Real.pi_pos]
