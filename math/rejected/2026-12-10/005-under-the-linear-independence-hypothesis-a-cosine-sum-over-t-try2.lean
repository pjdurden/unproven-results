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
/-- For any finite set `F` of at least two positive zeta zero ordinates, the oscillation
`t ↦ ∑_{γ ∈ F} cos (γ t)` attains its maximal value `|F|` only at `t = 0`. -/
def Result : Prop :=
  ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ zetaZeroOrdinates → 2 ≤ F.card →
    ∀ t : ℝ, t ≠ 0 → ∑ γ ∈ F, Real.cos (γ * t) < (F.card : ℝ)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH F hF hcard t ht
  have hH' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := hH
  have hle : ∀ γ ∈ F, Real.cos (γ * t) ≤ 1 := fun γ _ => Real.cos_le_one _
  by_contra hlt
  have hlt' : (F.card : ℝ) ≤ ∑ γ ∈ F, Real.cos (γ * t) := not_lt.1 hlt
  have hsum : ∑ γ ∈ F, Real.cos (γ * t) = ∑ γ ∈ F, (1 : ℝ) := by
    apply le_antisymm (Finset.sum_le_sum hle)
    simpa using hlt'
  have hall : ∀ γ ∈ F, Real.cos (γ * t) = 1 :=
    (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  have h1 : 1 < F.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
  have hca := hall a ha
  have hcb := hall b hb
  rw [Real.cos_eq_one_iff] at hca hcb
  obtain ⟨m, hm⟩ := hca
  obtain ⟨n, hn⟩ := hcb
  have haz : a ∈ zetaZeroOrdinates := hF ha
  have hbz : b ∈ zetaZeroOrdinates := hF hb
  have hapos : 0 < a := haz.1
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h0 : a * t = 0 := by rw [← hm]; simp
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact ht h
  have hrel : (n : ℝ) * a - (m : ℝ) * b = 0 := by
    have h1 : ((n : ℝ) * a - (m : ℝ) * b) * t = 0 := by
      calc ((n : ℝ) * a - (m : ℝ) * b) * t = (n : ℝ) * (a * t) - (m : ℝ) * (b * t) := by ring
        _ = (n : ℝ) * ((m : ℝ) * (2 * Real.pi)) - (m : ℝ) * ((n : ℝ) * (2 * Real.pi)) := by
          rw [← hm, ← hn]
        _ = 0 := by ring
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h ht
  have hinj : Function.Injective
      ![(⟨a, haz⟩ : zetaZeroOrdinates), (⟨b, hbz⟩ : zetaZeroOrdinates)] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; apply hab; simpa using congrArg Subtype.val hij
    · exfalso; apply hab; simpa using (congrArg Subtype.val hij).symm
    · rfl
  have hli := LinearIndependent.comp hH' _ hinj
  have hfun : ((fun γ : zetaZeroOrdinates => (γ : ℝ)) ∘
      ![(⟨a, haz⟩ : zetaZeroOrdinates), (⟨b, hbz⟩ : zetaZeroOrdinates)]) = ![a, b] := by
    ext i; fin_cases i <;> rfl
  rw [hfun] at hli
  have key := LinearIndependent.pair_iff.1 hli (n : ℚ) (-(m : ℚ)) (by
    rw [Rat.smul_def, Rat.smul_def]
    push_cast
    linarith [hrel])
  exact hm0 (by simpa using key.2)
