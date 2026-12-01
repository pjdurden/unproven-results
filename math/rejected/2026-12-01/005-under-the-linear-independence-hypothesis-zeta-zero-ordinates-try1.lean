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
  (∀ a b c d : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → c ∈ zetaZeroOrdinates →
      d ∈ zetaZeroOrdinates → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
  (∀ a b c : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → c ∈ zetaZeroOrdinates →
      a + b ≠ c) ∧
  (∀ a b : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → a ≠ b → Irrational (a / b))

-- @@ Proof
lemma ord_pos (x : zetaZeroOrdinates) : (0 : ℝ) < x := by
  obtain ⟨hx, _⟩ := x.2
  exact hx

lemma coeff_zero (h : Hypothesis) (f : zetaZeroOrdinates →₀ ℚ)
    (hf : Finsupp.linearCombination ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) f = 0) :
    f = 0 := by
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  exact linearIndependent_iff.mp h' f hf

lemma sidon (h : Hypothesis) (a b c d : zetaZeroOrdinates)
    (hs : (a : ℝ) + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  by_cases hac : a = c
  · left
    refine ⟨hac, ?_⟩
    apply Subtype.ext
    have : (a : ℝ) = c := congrArg Subtype.val hac
    linarith
  by_cases had : a = d
  · right
    refine ⟨had, ?_⟩
    apply Subtype.ext
    have : (a : ℝ) = d := congrArg Subtype.val had
    linarith
  exfalso
  have h0 := coeff_zero h
    (Finsupp.single a (1 : ℚ) + Finsupp.single b 1 - Finsupp.single c 1 - Finsupp.single d 1)
    (by
      simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
      linarith)
  have ha := DFunLike.congr_fun h0 a
  have hca : c ≠ a := fun e => hac e.symm
  have hda : d ≠ a := fun e => had e.symm
  by_cases hba : b = a
  · subst hba
    norm_num [Finsupp.single_apply, hca, hda] at ha
  · norm_num [Finsupp.single_apply, hca, hda, hba] at ha

lemma sumfree (h : Hypothesis) (a b c : zetaZeroOrdinates) : (a : ℝ) + b ≠ c := by
  classical
  intro hs
  have hapos := ord_pos a
  have hbpos := ord_pos b
  have hca : c ≠ a := by
    intro e
    have : (c : ℝ) = a := congrArg Subtype.val e
    linarith
  have hcb : c ≠ b := by
    intro e
    have : (c : ℝ) = b := congrArg Subtype.val e
    linarith
  have h0 := coeff_zero h
    (Finsupp.single a (1 : ℚ) + Finsupp.single b 1 - Finsupp.single c 1)
    (by
      simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
      linarith)
  have hc := DFunLike.congr_fun h0 c
  norm_num [Finsupp.single_apply, hca.symm, hcb.symm] at hc

lemma irr (h : Hypothesis) (a b : zetaZeroOrdinates) (hab : a ≠ b) :
    Irrational ((a : ℝ) / b) := by
  classical
  have hbpos := ord_pos b
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hbpos
  rintro ⟨q, hq⟩
  have hq' : (q : ℝ) * b = a := (eq_div_iff hb0).mp hq
  have h0 := coeff_zero h (Finsupp.single a (1 : ℚ) - Finsupp.single b q)
    (by
      simp only [map_sub, Finsupp.linearCombination_single, one_smul, Rat.smul_def]
      linarith)
  have ha := DFunLike.congr_fun h0 a
  norm_num [Finsupp.single_apply, hab.symm] at ha

theorem main : Hypothesis → Result := by
  intro h
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d ha hb hc hd hs
    have := sidon h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hs
    simpa [Subtype.mk.injEq] using this
  · intro a b c ha hb hc
    exact sumfree h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  · intro a b ha hb hab
    exact irr h ⟨a, ha⟩ ⟨b, hb⟩ (fun e => hab (congrArg Subtype.val e))
