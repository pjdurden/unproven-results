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
/-- Every finite-dimensional `ℚ`-subspace `V` of `ℝ` contains only finitely many zeta zero
ordinates, and at most `dim_ℚ V` of them. -/
def Result : Prop :=
  ∀ V : Submodule ℚ ℝ, FiniteDimensional ℚ V →
    (zetaZeroOrdinates ∩ (V : Set ℝ)).Finite ∧
    (zetaZeroOrdinates ∩ (V : Set ℝ)).ncard ≤ Module.finrank ℚ V

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h
  unfold Result
  intro V hV
  have h' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := h
  have hsub : zetaZeroOrdinates ∩ (V : Set ℝ) ⊆ zetaZeroOrdinates := Set.inter_subset_left
  have h1 : LinearIndependent ℚ
      (fun x : (zetaZeroOrdinates ∩ (V : Set ℝ) : Set ℝ) => (x : ℝ)) :=
    h'.comp (Set.inclusion hsub) (Set.inclusion_injective hsub)
  let g : (zetaZeroOrdinates ∩ (V : Set ℝ) : Set ℝ) → V := fun x => ⟨x.1, x.2.2⟩
  have h2 : LinearIndependent ℚ g := LinearIndependent.of_comp V.subtype h1
  have hfin : Finite (zetaZeroOrdinates ∩ (V : Set ℝ) : Set ℝ) := h2.finite
  refine ⟨Set.toFinite _, ?_⟩
  letI : Fintype (zetaZeroOrdinates ∩ (V : Set ℝ) : Set ℝ) := Fintype.ofFinite _
  have hc := h2.fintype_card_le_finrank
  first
    | (rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]; exact hc)
    | (rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; exact hc)
    | (rw [Set.ncard_def, Nat.card_eq_fintype_card]; exact hc)
    | (rw [← Set.Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; exact hc)

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result at hR
  show LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))
  rw [linearIndependent_iff']
  intro F c hsum i hi
  let w : F → ℝ := fun j => ((j.1 : zetaZeroOrdinates) : ℝ)
  have hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range w)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range w)
  obtain ⟨hfin, hcard⟩ := hR (Submodule.span ℚ (Set.range w)) hfd
  have hsubset : ((F.image Subtype.val : Finset ℝ) : Set ℝ) ⊆
      zetaZeroOrdinates ∩ ((Submodule.span ℚ (Set.range w) : Submodule ℚ ℝ) : Set ℝ) := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j.2, Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩⟩
  have hcardF : F.card ≤
      (zetaZeroOrdinates ∩ ((Submodule.span ℚ (Set.range w) : Submodule ℚ ℝ) : Set ℝ)).ncard := by
    have e1 : (F.image Subtype.val).card = F.card :=
      Finset.card_image_of_injective F Subtype.val_injective
    have e2 := Set.ncard_le_ncard hsubset hfin
    rw [Set.ncard_coe_finset] at e2
    omega
  have hrank : (Set.range w).finrank ℚ ≤ Fintype.card F := finrank_range_le_card w
  have hrank' : (Set.range w).finrank ℚ = Module.finrank ℚ (Submodule.span ℚ (Set.range w)) := rfl
  have hcardT : Fintype.card F = F.card := Fintype.card_coe F
  have hLI : LinearIndependent ℚ w := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    omega
  have key := (linearIndependent_iff'.mp hLI) Finset.univ (fun j => c j.1) ?_ ⟨i, hi⟩
    (Finset.mem_univ _)
  · exact key
  · show ∑ j : F, c j.1 • w j = 0
    have e : (∑ j : F, c j.1 • w j) = ∑ x ∈ F, c x • (x : ℝ) :=
      Finset.sum_coe_sort F (fun x => c x • (x : ℝ))
    rw [e]
    simpa using hsum
