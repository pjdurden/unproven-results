-- @@ Hyp
/-- The Inverse Galois Problem, positive answer: for every finite group `G` there is a
finite Galois extension `K / ℚ` whose Galois group `Gal(K/ℚ) = K ≃ₐ[ℚ] K` is isomorphic
to `G`. -/
def Hypothesis : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Nonempty (G ≃* (K ≃ₐ[ℚ] K))

-- @@ Stmt
/-- Each nontrivial finite group `G` occurs, for every `n`, as the Galois group over `ℚ` of
`n` pairwise distinct Galois subfields of one number field `K`. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G] (n : ℕ),
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K), FiniteDimensional ℚ K ∧
      ∃ L : Fin n → IntermediateField ℚ K, Function.Injective L ∧
        ∀ i, IsGalois ℚ (L i) ∧ Nonempty (G ≃* (L i ≃ₐ[ℚ] L i))

-- @@ Proof
/-- Galois-ness and the Galois group over `ℚ` do not depend on which `ℚ`-algebra structure
is chosen, since `Algebra ℚ E` is a subsingleton. -/
theorem transfer {E : Type} [Field E] {G : Type} [Group G] (A B : Algebra ℚ E)
    (hB : @IsGalois ℚ _ E _ B ∧ Nonempty (G ≃* @AlgEquiv ℚ E E _ _ _ B B)) :
    @IsGalois ℚ _ E _ A ∧ Nonempty (G ≃* @AlgEquiv ℚ E E _ _ _ A A) := by
  obtain rfl : A = B := Subsingleton.elim _ _
  exact hB

open IntermediateField IsGalois in
theorem main : Hypothesis → Result := by
  intro hyp G _ _ _ n
  obtain ⟨K, hF, hA, hfd, hgal, ⟨e⟩⟩ := hyp (Fin n → G)
  refine ⟨K, hF, hA, hfd, ?_⟩
  let φ : Fin n → ((K ≃ₐ[ℚ] K) →* G) := fun i =>
    (Pi.evalMonoidHom (fun _ : Fin n => G) i).comp e.symm.toMonoidHom
  have hφ : ∀ i, Function.Surjective (φ i) := by
    intro i g
    refine ⟨e (Pi.mulSingle i g), ?_⟩
    simp [φ]
  refine ⟨fun i => fixedField (φ i).ker, ?_, ?_⟩
  · intro i j hij
    have hk : (φ i).ker = (φ j).ker := by
      have h := congrArg IntermediateField.fixingSubgroup hij
      simp only [] at h
      rwa [fixingSubgroup_fixedField, fixingSubgroup_fixedField] at h
    by_contra hne
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have h1 : e (Pi.mulSingle j g) ∈ (φ i).ker := by
      rw [MonoidHom.mem_ker]
      simp [φ, hne]
    rw [hk, MonoidHom.mem_ker] at h1
    simp [φ] at h1
    exact hg h1
  · intro i
    refine transfer (E := ↥(fixedField (φ i).ker)) _ (fixedField (φ i).ker).algebra' ?_
    exact ⟨IsGalois.of_fixedField_normal_subgroup (φ i).ker,
      ⟨((QuotientGroup.quotientKerEquivOfSurjective (φ i) (hφ i)).symm).trans
        (normalAutEquivQuotient (φ i).ker)⟩⟩
