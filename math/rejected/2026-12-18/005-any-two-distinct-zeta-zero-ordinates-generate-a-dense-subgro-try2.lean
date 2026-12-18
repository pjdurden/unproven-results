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
/-- Any two distinct positive ordinates of nontrivial zeta zeros generate a dense
additive subgroup of `ℝ`. -/
def Result : Prop :=
  ∀ a b : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → a ≠ b →
    Dense ((AddSubgroup.closure ({a, b} : Set ℝ) : AddSubgroup ℝ) : Set ℝ)

-- @@ Proof
lemma ratio_irrational (h : Hypothesis) {a b : ℝ} (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hab : a ≠ b) : Irrational (a / b) := by
  have hb0 : b ≠ 0 := ne_of_gt hb.1
  let f : Fin 2 → zetaZeroOrdinates := ![⟨a, ha⟩, ⟨b, hb⟩]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hli : LinearIndependent ℚ ![a, b] := by
    have h2 := h.comp f hf
    convert h2 using 1
    funext i
    fin_cases i <;> rfl
  rintro ⟨q, hq⟩
  have hdiv : a / b * b = a := div_mul_cancel₀ a hb0
  have hrel : (1 : ℚ) • a + (-q) • b = 0 := by
    simp only [Rat.smul_def, Rat.cast_one, Rat.cast_neg, hq]
    linear_combination (-1 : ℝ) * hdiv
  exact one_ne_zero ((LinearIndependent.pair_iff.1 hli) 1 (-q) hrel).1

theorem main : Hypothesis → Result := by
  intro h a b ha hb hab
  exact dense_addSubgroupClosure_pair_iff.2 (ratio_irrational h ha hb hab)
