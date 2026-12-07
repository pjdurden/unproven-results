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

/-- Generic smoothness: every variety over a perfect field of characteristic `p > 0`
contains a nonempty open subscheme that is smooth over the base field. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ Smooth (U.ι ≫ sX)

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  intro h k _ _ p hp hc X sX hI hL hQ hS
  obtain ⟨Y, sY, f, _hY, hsm, hcomp, _hprop, U, hU, hiso⟩ :=
    h k p hp hc X sX hI hL hQ hS
  refine ⟨U, hU, ?_⟩
  have key : U.ι ≫ sX = inv (morphismRestrict f U) ≫ (f ⁻¹ᵁ U).ι ≫ sY := by
    rw [← hcomp, IsIso.eq_inv_comp, ← Category.assoc, morphismRestrict_ι,
      Category.assoc]
  rw [key]
  have h1 : Smooth (inv (morphismRestrict f U)) := inferInstance
  have h2 : Smooth (f ⁻¹ᵁ U).ι := inferInstance
  exact MorphismProperty.comp_mem @Smooth _ _ h1
    (MorphismProperty.comp_mem @Smooth _ _ h2 hsm)
