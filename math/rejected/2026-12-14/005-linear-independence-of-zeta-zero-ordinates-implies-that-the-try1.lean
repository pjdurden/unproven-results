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
/-- The positive ordinates of the nontrivial zeros of zeta form a Sidon set:
every pairwise sum determines its two summands up to order. -/
def Result : Prop :=
  ∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates,
  ∀ c ∈ zetaZeroOrdinates, ∀ d ∈ zetaZeroOrdinates,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h a ha b hb c hc d hd hsum
  have hEq : Finsupp.linearCombination ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))
      (Finsupp.single (⟨a, ha⟩ : zetaZeroOrdinates) (1:ℚ)
        + Finsupp.single (⟨b, hb⟩ : zetaZeroOrdinates) (1:ℚ))
      = Finsupp.linearCombination ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))
      (Finsupp.single (⟨c, hc⟩ : zetaZeroOrdinates) (1:ℚ)
        + Finsupp.single (⟨d, hd⟩ : zetaZeroOrdinates) (1:ℚ)) := by
    simpa only [map_add, Finsupp.linearCombination_single, one_smul] using hsum
  have key := h hEq
  by_cases hac : a = c
  · have e : (⟨a, ha⟩ : zetaZeroOrdinates) = ⟨c, hc⟩ := Subtype.ext hac
    rw [← e] at key
    have k2 := add_left_cancel key
    have k3 := (Finsupp.single_left_inj (one_ne_zero : (1:ℚ) ≠ 0)).mp k2
    left
    exact ⟨hac, congrArg Subtype.val k3⟩
  · by_cases had : a = d
    · have e : (⟨a, ha⟩ : zetaZeroOrdinates) = ⟨d, hd⟩ := Subtype.ext had
      rw [← e] at key
      rw [add_comm (Finsupp.single (⟨c, hc⟩ : zetaZeroOrdinates) (1:ℚ))] at key
      have k2 := add_left_cancel key
      have k3 := (Finsupp.single_left_inj (one_ne_zero : (1:ℚ) ≠ 0)).mp k2
      right
      exact ⟨had, congrArg Subtype.val k3⟩
    · exfalso
      have hx := DFunLike.congr_fun key ⟨a, ha⟩
      have e1 : (⟨c, hc⟩ : zetaZeroOrdinates) ≠ ⟨a, ha⟩ :=
        fun e => hac (congrArg Subtype.val e).symm
      have e2 : (⟨d, hd⟩ : zetaZeroOrdinates) ≠ ⟨a, ha⟩ :=
        fun e => had (congrArg Subtype.val e).symm
      have r1 : (Finsupp.single (⟨c, hc⟩ : zetaZeroOrdinates) (1:ℚ)) ⟨a, ha⟩ = 0 := by
        rw [Finsupp.single_apply, if_neg e1]
      have r2 : (Finsupp.single (⟨d, hd⟩ : zetaZeroOrdinates) (1:ℚ)) ⟨a, ha⟩ = 0 := by
        rw [Finsupp.single_apply, if_neg e2]
      have l1 : (Finsupp.single (⟨a, ha⟩ : zetaZeroOrdinates) (1:ℚ)) ⟨a, ha⟩ = 1 :=
        Finsupp.single_eq_same
      have l2 : (0:ℚ) ≤ (Finsupp.single (⟨b, hb⟩ : zetaZeroOrdinates) (1:ℚ)) ⟨a, ha⟩ := by
        rw [Finsupp.single_apply]
        split_ifs <;> norm_num
      rw [Finsupp.add_apply, Finsupp.add_apply, r1, r2, l1] at hx
      linarith
