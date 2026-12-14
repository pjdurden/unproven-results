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
/-- Any real number field `K` of degree `d` over `ℚ` contains at most `d` positive
ordinates of nontrivial zeros of the Riemann zeta function: every finite set of such
ordinates lying in `K` has at most `[K : ℚ]` elements. -/
def Result : Prop :=
  ∀ (K : IntermediateField ℚ ℝ), FiniteDimensional ℚ K →
    ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ zetaZeroOrdinates ∩ (K : Set ℝ) →
      F.card ≤ Module.finrank ℚ K

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h K hK F hF
  haveI := hK
  have hmem : ∀ x : F, (x : ℝ) ∈ zetaZeroOrdinates :=
    fun x => (hF (Finset.mem_coe.2 x.2)).1
  have hKm : ∀ x : F, (x : ℝ) ∈ K :=
    fun x => (hF (Finset.mem_coe.2 x.2)).2
  let g : F → zetaZeroOrdinates := fun x => ⟨x, hmem x⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simpa [g] using this
  let v : F → K := fun x => ⟨x, hKm x⟩
  have h1 : LinearIndependent ℚ ((fun γ : zetaZeroOrdinates => (γ : ℝ)) ∘ g) :=
    h.comp g hg
  have h2 : LinearIndependent ℚ (K.val.toLinearMap ∘ v) := by
    have heq : (K.val.toLinearMap ∘ v) = ((fun γ : zetaZeroOrdinates => (γ : ℝ)) ∘ g) := by
      funext x
      rfl
    rw [heq]
    exact h1
  have h3 : LinearIndependent ℚ v := LinearIndependent.of_comp _ h2
  have h4 : Fintype.card F ≤ Module.finrank ℚ K := h3.fintype_card_le_finrank
  simpa using h4
