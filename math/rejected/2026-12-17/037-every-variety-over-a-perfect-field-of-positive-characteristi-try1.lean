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

/-- Generic smoothness for varieties over perfect fields of positive characteristic:
every integral, separated `k`-scheme of finite type has a nonempty open subscheme
that is smooth over `k`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ Smooth (U.ι ≫ sX)

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  intro h k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, -, hsm, hcomp, -, U, hU, hiso⟩ := h k p hp hc X sX hX h1 h2 h3
  refine ⟨U, hU, ?_⟩
  haveI := hiso
  haveI := hsm
  have e := morphismRestrict_ι f U
  have hrw : U.ι ≫ sX
      = inv (morphismRestrict f U) ≫ ((morphismRestrict f U ≫ U.ι) ≫ sX) := by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [hrw, e, Category.assoc, hcomp]
  first
  | infer_instance
  | exact MorphismProperty.comp_mem @Smooth _ _ inferInstance
      (MorphismProperty.comp_mem @Smooth _ _ inferInstance hsm)
  | exact MorphismProperty.comp_mem _ _ _ inferInstance
      (MorphismProperty.comp_mem _ _ _ inferInstance hsm)
