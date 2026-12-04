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

/-- Every variety over a perfect field of positive characteristic is the image
of a proper surjective morphism from a smooth integral variety. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧
          ∀ x : X, ∃ y : Y, f.base y = x

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem open_subset_range {X Y : Scheme.{0}} (f : Y ⟶ X) (U : X.Opens)
    (hiso : IsIso (morphismRestrict f U)) :
    (U : Set X) ⊆ Set.range f.base := by
  intro x hx
  let z : U.toScheme := (⟨x, hx⟩ : U)
  have hz : (morphismRestrict f U).base ((inv (morphismRestrict f U)).base z) = z := by
    have h1 : (inv (morphismRestrict f U) ≫ morphismRestrict f U).base z
        = (𝟙 U.toScheme : U.toScheme ⟶ U.toScheme).base z := by
      rw [IsIso.inv_hom_id]
    first
      | exact h1
      | simpa using h1
  have h2 := congrArg (fun φ => φ.base ((inv (morphismRestrict f U)).base z))
    (morphismRestrict_ι f U)
  have h3 : U.ι.base ((morphismRestrict f U).base ((inv (morphismRestrict f U)).base z))
      = f.base ((f ⁻¹ᵁ U).ι.base ((inv (morphismRestrict f U)).base z)) := h2
  have h4 : U.ι.base ((morphismRestrict f U).base ((inv (morphismRestrict f U)).base z))
      = U.ι.base z := congrArg U.ι.base hz
  have h5 : U.ι.base z = x := by
    first
      | rfl
      | simp [z]
  exact ⟨(f ⁻¹ᵁ U).ι.base ((inv (morphismRestrict f U)).base z),
    h3.symm.trans (h4.trans h5)⟩

theorem surj_of_birational {X Y : Scheme.{0}} (hX : IsIntegral X) (f : Y ⟶ X)
    (hp : IsProper f) (hf : IsBirationalMorphism f) :
    ∀ x : X, ∃ y : Y, f.base y = x := by
  obtain ⟨U, hU, hiso⟩ := hf
  have hsub : (U : Set X) ⊆ Set.range f.base := open_subset_range f U hiso
  have hcl : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  have hd : Dense (U : Set X) := U.isOpen.dense hU
  intro x
  have hx : x ∈ closure (U : Set X) := by
    rw [hd.closure_eq]
    trivial
  exact closure_minimal hsub hcl hx

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, hY, hsm, hcomp, hprop, hbir⟩ := H k p hp hc X sX hX h1 h2 h3
  exact ⟨Y, sY, f, hY, hsm, hcomp, hprop, surj_of_birational hX f hprop hbir⟩
