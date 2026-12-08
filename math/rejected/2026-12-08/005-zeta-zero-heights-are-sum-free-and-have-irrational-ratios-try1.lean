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
/-- Zeta zero heights: rational ratios are trivial, and no height is a sum of two heights. -/
def Result : Prop :=
  (∀ ρ₁ ρ₂ : ℂ, 0 < ρ₁.re → ρ₁.re < 1 → 0 < ρ₁.im → riemannZeta ρ₁ = 0 →
      0 < ρ₂.re → ρ₂.re < 1 → 0 < ρ₂.im → riemannZeta ρ₂ = 0 →
      ∀ q : ℚ, ρ₁.im = (q : ℝ) * ρ₂.im → ρ₁.im = ρ₂.im) ∧
  (∀ ρ₁ ρ₂ ρ₃ : ℂ, 0 < ρ₁.re → ρ₁.re < 1 → 0 < ρ₁.im → riemannZeta ρ₁ = 0 →
      0 < ρ₂.re → ρ₂.re < 1 → 0 < ρ₂.im → riemannZeta ρ₂ = 0 →
      0 < ρ₃.re → ρ₃.re < 1 → 0 < ρ₃.im → riemannZeta ρ₃ = 0 →
      ρ₁.im + ρ₂.im ≠ ρ₃.im)

-- @@ Proof
lemma mem_ord {ρ : ℂ} (h1 : 0 < ρ.re) (h2 : ρ.re < 1) (h3 : 0 < ρ.im)
    (h4 : riemannZeta ρ = 0) : ρ.im ∈ zetaZeroOrdinates := by
  simp only [zetaZeroOrdinates, Set.mem_setOf_eq]
  exact ⟨h3, ρ, h1, h2, rfl, h4⟩

theorem main : Hypothesis → Result := by
  intro h
  rw [Hypothesis, linearIndependent_iff] at h
  refine ⟨?_, ?_⟩
  · intro ρ₁ ρ₂ r1 r1' i1 z1 r2 r2' i2 z2 q hq
    let a : zetaZeroOrdinates := ⟨ρ₁.im, mem_ord r1 r1' i1 z1⟩
    let b : zetaZeroOrdinates := ⟨ρ₂.im, mem_ord r2 r2' i2 z2⟩
    by_contra hne
    have hab : a ≠ b := fun e => hne (congrArg Subtype.val e)
    have hl := h (Finsupp.single a 1 - Finsupp.single b q) (by
      simp only [map_sub, Finsupp.linearCombination_single, Rat.smul_def,
        Rat.cast_one, one_mul]
      show ρ₁.im - (q : ℝ) * ρ₂.im = 0
      linarith)
    have hv := congrArg (fun l => l a) hl
    simp [Finsupp.single_apply, hab, Ne.symm hab] at hv
  · intro ρ₁ ρ₂ ρ₃ r1 r1' i1 z1 r2 r2' i2 z2 r3 r3' i3 z3 heq
    let a : zetaZeroOrdinates := ⟨ρ₁.im, mem_ord r1 r1' i1 z1⟩
    let b : zetaZeroOrdinates := ⟨ρ₂.im, mem_ord r2 r2' i2 z2⟩
    let c : zetaZeroOrdinates := ⟨ρ₃.im, mem_ord r3 r3' i3 z3⟩
    by_cases hca : c = a
    · have e : ρ₃.im = ρ₁.im := congrArg Subtype.val hca
      linarith
    by_cases hcb : c = b
    · have e : ρ₃.im = ρ₂.im := congrArg Subtype.val hcb
      linarith
    have hl := h (Finsupp.single a 1 + Finsupp.single b 1 - Finsupp.single c 1) (by
      simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
      show ρ₁.im + ρ₂.im - ρ₃.im = 0
      linarith)
    have hv := congrArg (fun l => l c) hl
    simp [Finsupp.single_apply, hca, hcb, Ne.symm hca, Ne.symm hcb] at hv
