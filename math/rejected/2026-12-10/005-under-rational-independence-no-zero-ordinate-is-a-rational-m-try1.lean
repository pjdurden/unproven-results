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
/-- `s` is a nontrivial zero of ζ in the open critical strip, in the upper half plane. -/
def UpperCriticalZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ riemannZeta s = 0

def Result : Prop :=
  (∀ s t : ℂ, UpperCriticalZero s → UpperCriticalZero t → s.im ≠ t.im →
      ∀ q : ℚ, s.im ≠ (q : ℝ) * t.im) ∧
  (∀ s t u : ℂ, UpperCriticalZero s → UpperCriticalZero t → UpperCriticalZero u →
      s.im + t.im ≠ u.im)

-- @@ Proof
lemma mem_of_zero {s : ℂ} (hs : UpperCriticalZero s) : s.im ∈ zetaZeroOrdinates := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  simp only [zetaZeroOrdinates, Set.mem_setOf_eq]
  exact ⟨h3, s, h1, h2, rfl, h4⟩

lemma pos_of_zero {s : ℂ} (hs : UpperCriticalZero s) : 0 < s.im := by
  obtain ⟨_, _, h3, _⟩ := hs
  exact h3

theorem main : Hypothesis → Result := by
  intro h
  have hli := linearIndependent_iff.mp h
  refine ⟨?_, ?_⟩
  · intro s t hs ht hne q hq
    let i : zetaZeroOrdinates := ⟨s.im, mem_of_zero hs⟩
    let j : zetaZeroOrdinates := ⟨t.im, mem_of_zero ht⟩
    have hij : i ≠ j := fun e => hne (congrArg Subtype.val e)
    have hl := hli (Finsupp.single i (1:ℚ) - Finsupp.single j q) (by
      simp only [map_sub, Finsupp.linearCombination_single]
      show (1:ℚ) • s.im - q • t.im = 0
      rw [Rat.smul_def, Rat.smul_def]
      push_cast
      linarith)
    have := congrArg (fun f => f i) hl
    simp [Finsupp.single_apply, hij, hij.symm] at this
  · intro s t u hs ht hu heq
    have hsp := pos_of_zero hs
    have htp := pos_of_zero ht
    let i : zetaZeroOrdinates := ⟨s.im, mem_of_zero hs⟩
    let j : zetaZeroOrdinates := ⟨t.im, mem_of_zero ht⟩
    let k : zetaZeroOrdinates := ⟨u.im, mem_of_zero hu⟩
    have hik : i ≠ k := by
      intro e
      have : s.im = u.im := congrArg Subtype.val e
      linarith
    have hjk : j ≠ k := by
      intro e
      have : t.im = u.im := congrArg Subtype.val e
      linarith
    have hl := hli (Finsupp.single i (1:ℚ) + Finsupp.single j 1 - Finsupp.single k 1) (by
      simp only [map_add, map_sub, Finsupp.linearCombination_single]
      show (1:ℚ) • s.im + (1:ℚ) • t.im - (1:ℚ) • u.im = 0
      simp only [one_smul]
      linarith)
    have := congrArg (fun f => f k) hl
    simp [Finsupp.single_apply, hik, hjk, hik.symm, hjk.symm] at this
