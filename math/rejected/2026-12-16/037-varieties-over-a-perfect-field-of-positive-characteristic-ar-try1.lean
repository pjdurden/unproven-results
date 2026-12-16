-- @@ Hyp
open AlgebraicGeometry CategoryTheory

/-- A morphism `f : Y ⟶ X` is birational if it restricts to an isomorphism
over some nonempty open subset `U` of `X`. Here `X` and `Y` are integral, so
`U` and its preimage are automatically dense. -/
def IsBirationalMorphism {X Y : Scheme.{0}} (f : Y ⟶ X) : Prop :=
  ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U)

/-- Resolution of singularities in positive characteristic, in every dimension.
Let `k` be a perfect field of characteristic `p > 0`, and let `X` be a variety
over `k`: an integral, separated scheme of finite type over `k`. Then there is
a smooth integral `k`-scheme `Y` and a proper birational `k`-morphism `Y ⟶ X`.
(The field must be perfect. Over an imperfect field the "smooth" version is
false: a variety whose function field is not separable over `k` has no smooth
birational model. The open problem over such fields asks for a regular `Y`.) -/
def Hypothesis : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧
          IsBirationalMorphism f

-- @@ Stmt
open AlgebraicGeometry CategoryTheory

/-- Generic smoothness: every variety over a perfect field of positive
characteristic has a dense open subscheme that is smooth over the base field.
Equivalently, the non-smooth locus of such a variety lies in a proper closed
subset, so a general point of the variety is a smooth point. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ Dense (U : Set X) ∧ Smooth (U.ι ≫ sX)

-- @@ Proof
open AlgebraicGeometry CategoryTheory

/-- An isomorphism of schemes is an open immersion. -/
lemma isOpenImmersion_of_isIso' {V Y : Scheme.{0}} (i : V ⟶ Y) [IsIso i] :
    IsOpenImmersion i := by
  first
    | infer_instance
    | exact IsOpenImmersion.of_isIso i
    | exact IsOpenImmersion.of_iso (asIso i)

/-- Precomposing a smooth morphism with an open immersion stays smooth. -/
lemma smooth_comp_openImmersion {V Y Z : Scheme.{0}} (i : V ⟶ Y) [IsOpenImmersion i]
    {g : Y ⟶ Z} (hg : Smooth g) : Smooth (i ≫ g) := by
  haveI := hg
  first
    | infer_instance
    | exact IsLocalAtSource.comp hg i
    | exact MorphismProperty.comp_mem _ _ _ inferInstance hg
    | exact MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance hg

/-- On an integral scheme every nonempty open subset is dense. -/
lemma dense_of_nonempty_open {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : (U : Set X).Nonempty) : Dense (U : Set X) := by
  have hpre : IsPreirreducible (Set.univ : Set X) := by
    haveI : IrreducibleSpace X := by
      first
        | infer_instance
        | exact IsIntegral.irreducibleSpace X
        | exact IsIntegral.irreducibleSpace
    first
      | exact IrreducibleSpace.isPreirreducible_univ _
      | exact IrreducibleSpace.isPreirreducible_univ
      | exact (IrreducibleSpace.isIrreducible_univ _).2
  rw [dense_iff_inter_open]
  intro V hV hVne
  have hUo : IsOpen (U : Set X) := by
    first | exact U.isOpen | exact U.2
  have h := hpre V (U : Set X) hV hUo (by simpa using hVne) (by simpa using hU)
  simpa using h

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hchar X sX hX hft hqc hsep
  obtain ⟨Y, sY, f, hY, hsm, hcomm, hprop, hbir⟩ := H k p hp hchar X sX hX hft hqc hsep
  -- step 1: unpack the birational datum
  have hbir' : ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U) := hbir
  obtain ⟨U, hUne, hiso⟩ := hbir'
  haveI := hiso
  haveI := hX
  -- step 5: density is formal from integrality
  refine ⟨U, hUne, dense_of_nonempty_open hUne, ?_⟩
  -- step 3: the restriction square is a square of `k`-schemes
  have key : morphismRestrict f U ≫ (U.ι ≫ sX) = (f ⁻¹ᵁ U).ι ≫ sY := by
    rw [← hcomm]
    first
      | exact morphismRestrict_ι_assoc f U sX
      | rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
      | simp [morphismRestrict_ι]
  -- step 4: invert the isomorphism
  have key2 : U.ι ≫ sX = inv (morphismRestrict f U) ≫ ((f ⁻¹ᵁ U).ι ≫ sY) := by
    rw [← key, IsIso.inv_hom_id_assoc]
  haveI := isOpenImmersion_of_isIso' (inv (morphismRestrict f U))
  rw [key2]
  -- step 2 and step 4: two applications of smoothness under open immersions
  exact smooth_comp_openImmersion _ (smooth_comp_openImmersion _ hsm)
