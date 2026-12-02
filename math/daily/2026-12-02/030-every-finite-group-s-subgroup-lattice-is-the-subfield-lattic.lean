-- @@ Hyp
/-- The Inverse Galois Problem, positive answer: for every finite group `G` there is a
finite Galois extension `K / ℚ` whose Galois group `Gal(K/ℚ) = K ≃ₐ[ℚ] K` is isomorphic
to `G`. -/
def Hypothesis : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Nonempty (G ≃* (K ≃ₐ[ℚ] K))

-- @@ Stmt
/-- Every finite group's subgroup lattice, turned upside down, is the lattice of
subfields of some number field. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ Nonempty (IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h G _ _
  obtain ⟨K, instF, instA, hfd, hgal, ⟨e⟩⟩ := h G
  refine ⟨K, instF, instA, hfd, ⟨?_⟩⟩
  exact (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := K)).trans
    (e.symm.mapSubgroup).dual
