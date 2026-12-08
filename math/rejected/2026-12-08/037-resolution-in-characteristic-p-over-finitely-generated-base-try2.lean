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

def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (R : Type) [CommRing R] (φ : k →+* R), φ.FiniteType →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of R)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧
        f ≫ sX ≫ Spec.map (CommRingCat.ofHom φ) = sY ∧
        IsProper f ∧ IsBirationalMorphism f

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hk R _ φ hφ X sX hX h1 h2 h3
  haveI := h1
  haveI := h2
  haveI := h3
  have hg1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ)) := by
    first
    | exact HasRingHomProperty.Spec_iff.mpr hφ
    | exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hφ
  have hg2 : QuasiCompact (Spec.map (CommRingCat.ofHom φ)) := by
    first
    | infer_instance
    | exact inferInstance
  have hg3 : IsSeparated (Spec.map (CommRingCat.ofHom φ)) := by
    first
    | infer_instance
    | exact inferInstance
  haveI := hg1
  haveI := hg2
  haveI := hg3
  have c1 : LocallyOfFiniteType (sX ≫ Spec.map (CommRingCat.ofHom φ)) := inferInstance
  have c2 : QuasiCompact (sX ≫ Spec.map (CommRingCat.ofHom φ)) := inferInstance
  have c3 : IsSeparated (sX ≫ Spec.map (CommRingCat.ofHom φ)) := inferInstance
  obtain ⟨Y, sY, f, hY, hs, hc, hpf, hb⟩ :=
    H k p hp hk X (sX ≫ Spec.map (CommRingCat.ofHom φ)) hX c1 c2 c3
  exact ⟨Y, sY, f, hY, hs, hc, hpf, hb⟩
