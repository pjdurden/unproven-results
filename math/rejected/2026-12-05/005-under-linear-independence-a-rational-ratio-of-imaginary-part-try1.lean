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
/-- A zero of the Riemann zeta function in the open critical strip. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0

/-- If the imaginary parts of two nontrivial zeros (both off the real axis) have rational
ratio `q`, then `q = 1` or `q = -1`. -/
def Result : Prop :=
  ∀ s t : ℂ, IsNontrivialZero s → IsNontrivialZero t → s.im ≠ 0 → t.im ≠ 0 →
    ∀ q : ℚ, s.im = (q : ℝ) * t.im → q = 1 ∨ q = -1

-- @@ Proof
lemma reflect_zero {s : ℂ} (hs : IsNontrivialZero s) : IsNontrivialZero (1 - s) := by
  obtain ⟨h0, h1, hz⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re]; linarith
  · simp only [Complex.sub_re, Complex.one_re]; linarith
  · have hn : ∀ n : ℕ, s ≠ -(n : ℂ) := by
      intro n hn
      have h2 := congrArg Complex.re hn
      simp at h2
      have h3 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h1' : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at h1
      exact lt_irrefl _ h1
    rw [riemannZeta_one_sub hn h1', hz]
    simp

lemma abs_im_mem {s : ℂ} (hs : IsNontrivialZero s) (h0 : s.im ≠ 0) :
    |s.im| ∈ zetaZeroOrdinates := by
  show 0 < |s.im| ∧ ∃ z : ℂ, 0 < z.re ∧ z.re < 1 ∧ z.im = |s.im| ∧ riemannZeta z = 0
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hr := reflect_zero hs
    refine ⟨abs_pos.mpr h0, 1 - s, hr.1, hr.2.1, ?_, hr.2.2⟩
    rw [abs_of_neg hneg]
    simp
  · refine ⟨abs_pos.mpr h0, s, hs.1, hs.2.1, ?_, hs.2.2⟩
    rw [abs_of_pos hpos]

lemma no_rational_relation (hH : Hypothesis) {a b : zetaZeroOrdinates} (hne : a ≠ b)
    (c : ℚ) (h : (a : ℝ) = (c : ℝ) * (b : ℝ)) : False := by
  have key := (linearIndependent_iff'.mp hH) {a, b}
    (fun i => if i = a then (1:ℚ) else -c)
  have e1 : (if a = a then (1:ℚ) else -c) = 1 := if_pos rfl
  have e2 : (if b = a then (1:ℚ) else -c) = -c := if_neg hne.symm
  have hsum : ∑ i ∈ ({a, b} : Finset zetaZeroOrdinates),
      (fun i => if i = a then (1:ℚ) else -c) i •
        (fun γ : zetaZeroOrdinates => (γ : ℝ)) i = 0 := by
    rw [Finset.sum_pair hne]
    show (if a = a then (1:ℚ) else -c) • (a : ℝ) + (if b = a then (1:ℚ) else -c) • (b : ℝ) = 0
    rw [e1, e2, Rat.smul_def, Rat.smul_def, h]
    push_cast
    ring
  have h4 := key hsum a (Finset.mem_insert_self _ _)
  simp at h4

theorem main : Hypothesis → Result := by
  intro hH s t hs ht hs0 ht0 q hq
  have habs : |s.im| = ((|q| : ℚ) : ℝ) * |t.im| := by
    rw [hq, abs_mul]
    norm_cast
  by_cases hab : |s.im| = |t.im|
  · have ht1 : |t.im| ≠ 0 := abs_ne_zero.mpr ht0
    have h1 : ((|q| : ℚ) : ℝ) = 1 := by
      have h2 : ((|q| : ℚ) : ℝ) * |t.im| = 1 * |t.im| := by
        rw [← habs, hab, one_mul]
      exact mul_right_cancel₀ ht1 h2
    have h3 : |q| = 1 := by exact_mod_cast h1
    exact (abs_eq zero_le_one).mp h3
  · exfalso
    exact no_rational_relation hH (a := ⟨|s.im|, abs_im_mem hs hs0⟩)
      (b := ⟨|t.im|, abs_im_mem ht ht0⟩)
      (fun h => hab (congrArg Subtype.val h)) |q| habs
