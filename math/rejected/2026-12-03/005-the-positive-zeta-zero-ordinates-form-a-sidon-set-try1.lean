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
/-- Sidon property of the positive zeta zero ordinates: every sum of two ordinates
determines the pair (as an unordered pair). -/
def Result : Prop :=
  ∀ a b c d : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates →
    c ∈ zetaZeroOrdinates → d ∈ zetaZeroOrdinates →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

-- @@ Proof
theorem sidon_of_hyp (h : Hypothesis) (a b c d : zetaZeroOrdinates)
    (hs : (a : ℝ) + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  by_cases hca : c = a
  · subst hca
    left
    exact ⟨rfl, Subtype.ext (by linarith)⟩
  by_cases hda : d = a
  · subst hda
    right
    exact ⟨rfl, Subtype.ext (by linarith)⟩
  exfalso
  have key := linearIndependent_iff.mp h'
    (Finsupp.single a (1:ℚ) + Finsupp.single b (1:ℚ)
      - Finsupp.single c (1:ℚ) - Finsupp.single d (1:ℚ))
    (by
      simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
      linarith)
  have hfa := DFunLike.congr_fun key a
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_zero, Pi.add_apply,
    Pi.sub_apply, Pi.zero_apply] at hfa
  have e1 : (Finsupp.single a (1:ℚ)) a = 1 := Finsupp.single_eq_same
  have e2 : 0 ≤ (Finsupp.single b (1:ℚ)) a := by
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  have e3 : (Finsupp.single c (1:ℚ)) a = 0 := by
    rw [Finsupp.single_apply, if_neg hca]
  have e4 : (Finsupp.single d (1:ℚ)) a = 0 := by
    rw [Finsupp.single_apply, if_neg hda]
  linarith

theorem main : Hypothesis → Result := by
  intro h a b c d ha hb hc hd hs
  rcases sidon_of_hyp h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · right
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
