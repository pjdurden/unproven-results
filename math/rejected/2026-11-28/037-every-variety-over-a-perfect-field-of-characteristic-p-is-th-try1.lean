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

/-- Every variety over a perfect field of characteristic `p` is the image of a
smooth integral variety under a proper surjective morphism that is an
isomorphism over a nonempty open subset. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧
          AlgebraicGeometry.Surjective f ∧ IsBirationalMorphism f

-- @@ Proof
open AlgebraicGeometry CategoryTheory

lemma surj_of_proper_iso_over_open {X Y : Scheme.{0}} (f : Y ⟶ X) [IsIntegral X]
    [IsProper f] (U : X.Opens) (hU : (U : Set X).Nonempty)
    [IsIso (morphismRestrict f U)] : AlgebraicGeometry.Surjective f := by
  have hsurj : Function.Surjective (morphismRestrict f U).base := by
    first
    | exact (inferInstance : AlgebraicGeometry.Surjective (morphismRestrict f U)).surj
    | exact fun y => ⟨(inv (morphismRestrict f U)).base y, by
        rw [← Scheme.comp_base_apply, IsIso.inv_hom_id]; rfl⟩
    | exact fun y => ⟨(inv (morphismRestrict f U)).base y, by
        rw [← Scheme.comp_base_apply, IsIso.inv_hom_id]; simp⟩
  have hsub : (U : Set X) ⊆ Set.range f.base := by
    intro x hx
    obtain ⟨z, hz⟩ := hsurj ⟨x, hx⟩
    refine ⟨(f ⁻¹ᵁ U).ι.base z, ?_⟩
    have e := congrArg (fun g => g.base z) (morphismRestrict_ι f U)
    have e' : U.ι.base ((morphismRestrict f U).base z) = f.base ((f ⁻¹ᵁ U).ι.base z) := by
      first
      | simpa only [Scheme.comp_base_apply] using e
      | exact e
    rw [← e', hz]
    all_goals first | rfl | simp
  have hclm : IsClosedMap f.base := by
    first
    | exact f.isClosedMap
    | exact Scheme.Hom.isClosedMap f
    | exact MorphismProperty.universally_le _ _ (UniversallyClosed.out (f := f))
  have hcl : IsClosed (Set.range f.base) := hclm.isClosed_range
  have hd : Dense (Set.range f.base) := (U.isOpen.dense hU).mono hsub
  have huniv : Set.range f.base = Set.univ := by
    rw [← hcl.closure_eq]
    exact hd.closure_eq
  refine ⟨?_⟩
  first
  | exact Set.range_eq_univ.mp huniv
  | exact Set.range_iff_surjective.mp huniv
  | exact fun x => by
      have hx : x ∈ Set.range f.base := huniv ▸ Set.mem_univ x
      exact hx

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, hY, hs, hf, hP, U, hU, hiso⟩ := H k p hp hc X sX hX h1 h2 h3
  haveI := hX
  haveI := hP
  haveI := hiso
  exact ⟨Y, sY, f, hY, hs, hf, hP, surj_of_proper_iso_over_open f U hU, U, hU, hiso⟩

theorem reverse : Result → Hypothesis := by
  intro R k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, hY, hs, hf, hP, _, hB⟩ := R k p hp hc X sX hX h1 h2 h3
  exact ⟨Y, sY, f, hY, hs, hf, hP, hB⟩
