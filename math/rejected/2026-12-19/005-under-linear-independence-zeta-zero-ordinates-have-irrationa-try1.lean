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
def Result : Prop :=
  (∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates, a ≠ b → ∀ q : ℚ, a ≠ (q : ℝ) * b) ∧
  (∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates, ∀ c ∈ zetaZeroOrdinates, a + b ≠ c) ∧
  (∀ a ∈ zetaZeroOrdinates, ∀ b ∈ zetaZeroOrdinates, ∀ c ∈ zetaZeroOrdinates,
      a ≠ c → a + c ≠ 2 * b)

-- @@ Proof
theorem lc_zero (h : Hypothesis) (l : zetaZeroOrdinates →₀ ℚ)
    (hl : Finsupp.linearCombination ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) l = 0) :
    l = 0 := by
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  exact linearIndependent_iff.mp h' l hl

theorem ratio (h : Hypothesis) (a b : ℝ) (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hab : a ≠ b) (q : ℚ) : a ≠ (q : ℝ) * b := by
  intro heq
  have hl := lc_zero h
    (Finsupp.single (⟨a, ha⟩ : zetaZeroOrdinates) (1 : ℚ)
      - Finsupp.single (⟨b, hb⟩ : zetaZeroOrdinates) q) (by
    simp [Finsupp.linearCombination_single, Rat.smul_def]
    try linarith)
  have h2 := congrArg (fun f => f (⟨a, ha⟩ : zetaZeroOrdinates)) hl
  simp [Finsupp.single_apply, hab, hab.symm] at h2

theorem sumfree (h : Hypothesis) (a b c : ℝ) (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hc : c ∈ zetaZeroOrdinates) : a + b ≠ c := by
  intro heq
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have hac : a ≠ c := by intro e; linarith
  have hbc : b ≠ c := by intro e; linarith
  have hl := lc_zero h
    (Finsupp.single (⟨a, ha⟩ : zetaZeroOrdinates) (1 : ℚ)
      + Finsupp.single (⟨b, hb⟩ : zetaZeroOrdinates) (1 : ℚ)
      - Finsupp.single (⟨c, hc⟩ : zetaZeroOrdinates) (1 : ℚ)) (by
    simp [Finsupp.linearCombination_single]
    try linarith)
  have h2 := congrArg (fun f => f (⟨c, hc⟩ : zetaZeroOrdinates)) hl
  simp [Finsupp.single_apply, hac, hbc, hac.symm, hbc.symm] at h2

theorem apfree (h : Hypothesis) (a b c : ℝ) (ha : a ∈ zetaZeroOrdinates)
    (hb : b ∈ zetaZeroOrdinates) (hc : c ∈ zetaZeroOrdinates) (hac : a ≠ c) :
    a + c ≠ 2 * b := by
  intro heq
  have hba : b ≠ a := by
    intro e
    apply hac
    linarith
  have hl := lc_zero h
    (Finsupp.single (⟨a, ha⟩ : zetaZeroOrdinates) (1 : ℚ)
      + Finsupp.single (⟨c, hc⟩ : zetaZeroOrdinates) (1 : ℚ)
      - Finsupp.single (⟨b, hb⟩ : zetaZeroOrdinates) (2 : ℚ)) (by
    simp [Finsupp.linearCombination_single, Rat.smul_def]
    try linarith)
  have h2 := congrArg (fun f => f (⟨a, ha⟩ : zetaZeroOrdinates)) hl
  simp [Finsupp.single_apply, hac, hac.symm, hba, hba.symm] at h2

theorem main : Hypothesis → Result := by
  intro h
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab q
    exact ratio h a b ha hb hab q
  · intro a ha b hb c hc
    exact sumfree h a b c ha hb hc
  · intro a ha b hb c hc hac
    exact apfree h a b c ha hb hc hac
