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
/-- Every real number field `K` contains only finitely many positive ordinates of
nontrivial zeta zeros, and at most `[K : ℚ]` of them. -/
def Result : Prop :=
  ∀ (K : IntermediateField ℚ ℝ), FiniteDimensional ℚ K →
    {γ : ℝ | γ ∈ zetaZeroOrdinates ∧ γ ∈ K}.Finite ∧
    Set.ncard {γ : ℝ | γ ∈ zetaZeroOrdinates ∧ γ ∈ K} ≤ Module.finrank ℚ K

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h K hK
  haveI : FiniteDimensional ℚ K := hK
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  set T : Set ℝ := {γ : ℝ | γ ∈ zetaZeroOrdinates ∧ γ ∈ K} with hT
  have hinj : Function.Injective
      (fun γ : T => (⟨γ.1, γ.2.1⟩ : zetaZeroOrdinates)) := by
    intro a b hab
    apply Subtype.ext
    have h2 := congrArg Subtype.val hab
    first
      | exact h2
      | simpa using h2
  have hli : LinearIndependent ℚ (fun γ : T => (⟨γ.1, γ.2.2⟩ : K)) := by
    apply LinearIndependent.of_comp (K.val.toLinearMap)
    have heq : (⇑K.val.toLinearMap ∘ fun γ : T => (⟨γ.1, γ.2.2⟩ : K)) =
        (fun γ : zetaZeroOrdinates => (γ : ℝ)) ∘
          (fun γ : T => (⟨γ.1, γ.2.1⟩ : zetaZeroOrdinates)) := by
      funext γ
      first
        | rfl
        | simp
    rw [heq]
    exact h'.comp _ hinj
  have hTfin : Finite T := by
    first
      | exact hli.finite
      | exact hli.finite_of_isNoetherian
  have hfin : T.Finite := Set.toFinite T
  refine ⟨hfin, ?_⟩
  haveI : Fintype T := Fintype.ofFinite T
  have hcard : Fintype.card T ≤ Module.finrank ℚ K := hli.fintype_card_le_finrank
  have hnc : T.ncard = Fintype.card T := by
    first
      | rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      | rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      | rw [Set.ncard_def, Set.encard, PartENat.card_eq_coe_fintype_card]; rfl
  rw [hnc]
  exact hcard
