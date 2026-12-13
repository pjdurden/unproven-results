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
/-- Distinct finite sets of positive zeta zero ordinates have distinct sums. -/
def Result : Prop :=
  ∀ A B : Finset ℝ, (↑A : Set ℝ) ⊆ zetaZeroOrdinates → (↑B : Set ℝ) ⊆ zetaZeroOrdinates →
    ∑ x ∈ A, x = ∑ x ∈ B, x → A = B

-- @@ Proof
open Classical in
def coef (A B : Finset ℝ) (y : ℝ) : ℚ :=
  (if y ∈ A then 1 else 0) - (if y ∈ B then 1 else 0)

open Classical in
theorem sum_ind (S T : Finset ℝ) (hT : T ⊆ S) :
    ∑ y ∈ S, (if y ∈ T then (1 : ℚ) else 0) • y = ∑ y ∈ T, y := by
  have h : ∑ y ∈ T, (if y ∈ T then (1 : ℚ) else 0) • y
      = ∑ y ∈ S, (if y ∈ T then (1 : ℚ) else 0) • y :=
    Finset.sum_subset hT (fun y _ hy => by simp [hy])
  rw [← h]
  exact Finset.sum_congr rfl (fun y hy => by simp [hy])

open Classical in
theorem main : Hypothesis → Result := by
  classical
  intro H A B hA hB hsum
  have H' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := H
  have hAB : ∀ y ∈ A ∪ B, y ∈ zetaZeroOrdinates := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact hA (Finset.mem_coe.mpr h)
    · exact hB (Finset.mem_coe.mpr h)
  have hA' : A ⊆ A ∪ B := fun x hx => Finset.mem_union_left _ hx
  have hB' : B ⊆ A ∪ B := fun x hx => Finset.mem_union_right _ hx
  have key : ∑ y ∈ A ∪ B, coef A B y • y = 0 := by
    simp only [coef, sub_smul, Finset.sum_sub_distrib]
    rw [sum_ind _ _ hA', sum_ind _ _ hB', hsum, sub_self]
  let s : Finset zetaZeroOrdinates := (A ∪ B).subtype (· ∈ zetaZeroOrdinates)
  have h2 : ∑ x ∈ s, coef A B (x : ℝ) • (x : ℝ) = 0 := by
    refine Eq.trans ?_ key
    have hm : s.map (Function.Embedding.subtype _) = A ∪ B :=
      Finset.subtype_map_of_mem (p := (· ∈ zetaZeroOrdinates)) hAB
    (rw [← hm, Finset.sum_map]) <;> rfl
  have hz := (linearIndependent_iff'.mp H') s (fun x => coef A B (x : ℝ)) h2
  ext y
  constructor
  · intro hy
    have hyZ : y ∈ zetaZeroOrdinates := hA (Finset.mem_coe.mpr hy)
    have hmem : (⟨y, hyZ⟩ : zetaZeroOrdinates) ∈ s :=
      Finset.mem_subtype.mpr (Finset.mem_union_left _ hy)
    have h0 := hz _ hmem
    by_contra hnB
    simp [coef, hy, hnB] at h0
  · intro hy
    have hyZ : y ∈ zetaZeroOrdinates := hB (Finset.mem_coe.mpr hy)
    have hmem : (⟨y, hyZ⟩ : zetaZeroOrdinates) ∈ s :=
      Finset.mem_subtype.mpr (Finset.mem_union_right _ hy)
    have h0 := hz _ hmem
    by_contra hnA
    simp [coef, hy, hnA] at h0
