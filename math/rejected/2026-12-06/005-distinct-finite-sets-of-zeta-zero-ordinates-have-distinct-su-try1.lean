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
/-- Distinct finite sets of positive ordinates of nontrivial zeta zeros have distinct sums. -/
def Result : Prop :=
  ∀ S T : Finset ℝ, (↑S : Set ℝ) ⊆ zetaZeroOrdinates → (↑T : Set ℝ) ⊆ zetaZeroOrdinates →
    ∑ x ∈ S, x = ∑ x ∈ T, x → S = T

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  unfold Result
  intro S T hS hT hsum
  classical
  have hinj : Set.InjOn (Subtype.val : zetaZeroOrdinates → ℝ)
      (Subtype.val ⁻¹' ↑(S ∪ T)) := fun a _ b _ hab => Subtype.ext hab
  let U : Finset zetaZeroOrdinates := (S ∪ T).preimage Subtype.val hinj
  let c : ℝ → ℚ := fun x => (if x ∈ S then 1 else 0) - (if x ∈ T then 1 else 0)
  have key : ∑ i ∈ U, c i • (i : ℝ) = 0 := by
    have h1 : ∑ i ∈ U, c i • (i : ℝ) = ∑ x ∈ S ∪ T, c x • x := by
      exact Finset.sum_preimage Subtype.val (S ∪ T) hinj (fun x => c x • x)
        (by
          intro x hx hxr
          exfalso
          apply hxr
          rcases Finset.mem_union.mp hx with hx | hx
          · exact ⟨⟨x, hS hx⟩, rfl⟩
          · exact ⟨⟨x, hT hx⟩, rfl⟩)
    rw [h1]
    have h2 : ∀ x : ℝ, c x • x
        = (if x ∈ S then x else 0) - (if x ∈ T then x else 0) := by
      intro x
      simp only [c]
      split_ifs <;> simp [sub_smul]
    have hA : ∀ A : Finset ℝ, A ⊆ S ∪ T →
        ∑ x ∈ S ∪ T, (if x ∈ A then x else 0) = ∑ x ∈ A, x := by
      intro A hA
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx => hx.2, fun hx => ⟨hA hx, hx⟩⟩
    simp only [h2]
    rw [Finset.sum_sub_distrib,
      hA S (fun x hx => Finset.mem_union_left _ hx),
      hA T (fun x hx => Finset.mem_union_right _ hx), hsum, sub_self]
  have hli := linearIndependent_iff'.mp h
  have hz : ∀ x : ℝ, x ∈ S ∪ T → c x = 0 := by
    intro x hx
    have hxZ : x ∈ zetaZeroOrdinates := by
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact hS hx'
      · exact hT hx'
    have := hli U (fun i => c i) key ⟨x, hxZ⟩ (Finset.mem_preimage.mpr hx)
    exact this
  ext x
  constructor
  · intro hx
    have := hz x (Finset.mem_union_left _ hx)
    by_contra hxT
    simp [c, hx, hxT] at this
  · intro hx
    have := hz x (Finset.mem_union_right _ hx)
    by_contra hxS
    simp [c, hx, hxS] at this
