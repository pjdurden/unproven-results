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

/-- Every proper variety over a perfect field of characteristic `p > 0` is
birational over `k` to a smooth, proper, integral `k`-scheme: nonempty opens
`U ⊆ X` and `V ⊆ Y` are isomorphic compatibly with the maps to `Spec k`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧
          ∃ (U : X.Opens) (V : Y.Opens), (U : Set X).Nonempty ∧ (V : Set Y).Nonempty ∧
            ∃ e : (V : Scheme) ≅ (U : Scheme), e.hom ≫ U.ι ≫ sX = V.ι ≫ sY

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX hprop
  obtain ⟨Y, sY, f, hY, hsm, hcomm, hf, U, hU, hiso⟩ :=
    H k p hp hc X sX hX (by infer_instance) (by infer_instance) (by infer_instance)
  refine ⟨Y, sY, hY, hsm, ?_, U, f ⁻¹ᵁ U, hU, ?_, asIso (f ∣_ U), ?_⟩
  · rw [← hcomm]
    first
      | infer_instance
      | exact MorphismProperty.comp_mem _ f sX hf hprop
  · obtain ⟨x, hx⟩ := hU
    rw [← Scheme.Opens.range_ι] at hx
    obtain ⟨u, -⟩ := hx
    refine ⟨(f ⁻¹ᵁ U).ι.base ((inv (f ∣_ U)).base u), ?_⟩
    rw [← Scheme.Opens.range_ι]
    exact ⟨_, rfl⟩
  · rw [asIso_hom, morphismRestrict_ι_assoc, hcomm]
