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

/-- Every complete variety over a perfect field of characteristic `p` is
birational over `k` to a smooth complete variety: there is a smooth, proper,
integral `k`-scheme `Y`, nonempty opens `V ⊆ Y` and `U ⊆ X`, and a
`k`-isomorphism `V ≅ U`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧
        ∃ (V : Y.Opens) (U : X.Opens), (U : Set X).Nonempty ∧
          ∃ e : V.toScheme ≅ U.toScheme, e.hom ≫ U.ι ≫ sX = V.ι ≫ sY

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro H k _ _ p hp hc X sX hX hft hqc hpr
  haveI : IsProper sX := hpr
  obtain ⟨Y, sY, f, hY, hsm, hcomp, hf, U, hU, hiso⟩ :=
    H k p hp hc X sX hX hft hqc inferInstance
  haveI : IsProper f := hf
  haveI : IsIso (morphismRestrict f U) := hiso
  refine ⟨Y, sY, hY, hsm, ?_, f ⁻¹ᵁ U, U, hU, asIso (morphismRestrict f U), ?_⟩
  · rw [← hcomp]
    first
      | infer_instance
      | exact MorphismProperty.comp_mem @IsProper f sX hf hpr
  · rw [asIso_hom, ← Category.assoc, morphismRestrict_ι, Category.assoc, hcomp]
