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

/-- Every proper integral scheme over a perfect field of characteristic `p > 0`
is birational to a smooth proper integral `k`-scheme: a nonempty open of `X` is
`k`-isomorphic to an open of `Y`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → IsProper sX → QuasiCompact sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧
        ∃ (U : X.Opens) (V : Y.Opens) (e : (V : Scheme.{0}) ≅ (U : Scheme.{0})),
          (U : Set X).Nonempty ∧ e.hom ≫ U.ι ≫ sX = V.ι ≫ sY

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX hprop hqc
  haveI := hprop
  obtain ⟨Y, sY, f, hY, hsm, hcomp, hf, U, hU, hiso⟩ :=
    H k p hp hc X sX hX inferInstance hqc inferInstance
  haveI := hiso
  haveI := hf
  refine ⟨Y, sY, hY, hsm, ?_, U, f ⁻¹ᵁ U, asIso (morphismRestrict f U), hU, ?_⟩
  · subst hcomp
    first
      | infer_instance
      | exact MorphismProperty.comp_mem _ _ _ hf hprop
  · first
      | (rw [asIso_hom, ← Category.assoc, morphismRestrict_ι, Category.assoc, hcomp])
      | (simp only [asIso_hom]
         rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hcomp])
      | (subst hcomp
         simp [morphismRestrict_ι_assoc])
