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
/-- `s` is a nontrivial zero of `ζ` in the critical strip, in the upper half-plane. -/
def IsUpperZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ riemannZeta s = 0

/-- The ordinates of the nontrivial zeros form a sum-free set, and no two distinct
ordinates have a rational ratio. -/
def Result : Prop :=
  (∀ s t u : ℂ, IsUpperZero s → IsUpperZero t → IsUpperZero u → s.im + t.im ≠ u.im) ∧
  (∀ s t : ℂ, IsUpperZero s → IsUpperZero t → ∀ q : ℚ, (q : ℝ) * s.im = t.im → s.im = t.im)

-- @@ Proof
lemma ord_pos (γ : zetaZeroOrdinates) : 0 < (γ : ℝ) := by
  have h := γ.2
  simp only [zetaZeroOrdinates, Set.mem_setOf_eq] at h
  exact h.1

lemma mem_of_upper {s : ℂ} (h : IsUpperZero s) : s.im ∈ zetaZeroOrdinates := by
  simp only [zetaZeroOrdinates, Set.mem_setOf_eq]
  exact ⟨h.2.2.1, s, h.1, h.2.1, rfl, h.2.2.2⟩

lemma sum_free (h : Hypothesis) {a b c : zetaZeroOrdinates}
    (habc : (a : ℝ) + b = c) : False := by
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  have hac : a ≠ c := by
    intro e
    have e' : (a : ℝ) = c := congrArg Subtype.val e
    linarith [ord_pos b]
  have hbc : b ≠ c := by
    intro e
    have e' : (b : ℝ) = c := congrArg Subtype.val e
    linarith [ord_pos a]
  have h0 := linearIndependent_iff.mp h'
    (Finsupp.single a (1 : ℚ) + Finsupp.single b 1 - Finsupp.single c 1) (by
      simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
      linarith)
  have hc := DFunLike.congr_fun h0 c
  simp [Finsupp.single_apply, hac, hbc] at hc <;> norm_num at hc

lemma ratio_rigid (h : Hypothesis) {a b : zetaZeroOrdinates} (q : ℚ)
    (hq : (q : ℝ) * a = b) (hne : (a : ℝ) ≠ b) : False := by
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  have hab : a ≠ b := by
    intro e
    exact hne (congrArg Subtype.val e)
  have h0 := linearIndependent_iff.mp h'
    (Finsupp.single a q - Finsupp.single b 1) (by
      simp only [map_sub, Finsupp.linearCombination_single, one_smul, Rat.smul_def]
      linarith)
  have hb := DFunLike.congr_fun h0 b
  simp [Finsupp.single_apply, hab] at hb <;> norm_num at hb

theorem main : Hypothesis → Result := by
  intro h
  refine ⟨fun s t u hs ht hu e => ?_, fun s t hs ht q hq => ?_⟩
  · exact sum_free h (a := ⟨s.im, mem_of_upper hs⟩) (b := ⟨t.im, mem_of_upper ht⟩)
      (c := ⟨u.im, mem_of_upper hu⟩) e
  · by_contra hne
    exact ratio_rigid h (a := ⟨s.im, mem_of_upper hs⟩) (b := ⟨t.im, mem_of_upper ht⟩)
      q hq hne
