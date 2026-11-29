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
/-- Sidon property of the zeta zero ordinates: a sum of two ordinates determines
the unordered pair of summands. -/
def Result : Prop :=
  ∀ a b c d : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates →
    c ∈ zetaZeroOrdinates → d ∈ zetaZeroOrdinates →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

-- @@ Proof
theorem pair_single_eq {α : Type*} (x y z w : α)
    (h : Finsupp.single x (1:ℚ) + Finsupp.single y 1
      = Finsupp.single z 1 + Finsupp.single w 1) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  classical
  by_cases hxz : x = z
  · left
    subst hxz
    refine ⟨rfl, ?_⟩
    have h2 := add_left_cancel h
    exact (Finsupp.single_left_inj (one_ne_zero)).1 h2
  · by_cases hxw : x = w
    · right
      subst hxw
      refine ⟨rfl, ?_⟩
      rw [add_comm (Finsupp.single z (1:ℚ))] at h
      have h2 := add_left_cancel h
      exact (Finsupp.single_left_inj (one_ne_zero)).1 h2
    · exfalso
      have h3 := congrArg (fun f : α →₀ ℚ => f x) h
      simp [Finsupp.single_apply, hxz, Ne.symm hxz, hxw, Ne.symm hxw] at h3
      all_goals (split_ifs at h3 <;> norm_num at h3)

theorem main : Hypothesis → Result := by
  intro h a b c d ha hb hc hd hsum
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  have hl : Finsupp.linearCombination ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))
      ((Finsupp.single (⟨a, ha⟩ : zetaZeroOrdinates) (1:ℚ)
          + Finsupp.single (⟨b, hb⟩ : zetaZeroOrdinates) 1)
        - (Finsupp.single (⟨c, hc⟩ : zetaZeroOrdinates) 1
          + Finsupp.single (⟨d, hd⟩ : zetaZeroOrdinates) 1)) = 0 := by
    rw [map_sub, map_add, map_add]
    simp [Finsupp.linearCombination_single]
    all_goals linarith
  have hl0 := linearIndependent_iff.mp h' _ hl
  have key := sub_eq_zero.mp hl0
  rcases pair_single_eq _ _ _ _ key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · right
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
