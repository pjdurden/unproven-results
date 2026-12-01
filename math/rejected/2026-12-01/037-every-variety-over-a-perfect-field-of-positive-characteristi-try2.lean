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

/-- Every variety over a perfect field of characteristic `p > 0` is the image of a
proper surjective morphism from a smooth variety over the same field. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ QuasiCompact sY ∧ IsSeparated sY ∧
          f ≫ sX = sY ∧ IsProper f ∧ Function.Surjective f

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, hY, hsm, hcomm, hprop, U, hUne, hiso⟩ :=
    H k p hp hc X sX hX h1 h2 h3
  subst hcomm
  haveI := hprop
  haveI := h2
  haveI := h3
  haveI := hiso
  refine ⟨Y, f ≫ sX, f, hY, hsm, inferInstance, inferInstance, rfl, hprop, ?_⟩
  have hsub : (U : Set X) ⊆ Set.range f := by
    intro x hx
    obtain ⟨y', hy'⟩ := (morphismRestrict f U).surjective ⟨x, hx⟩
    refine ⟨y'.1, ?_⟩
    have h := morphismRestrict_base_coe f U y'
    first
      | (rw [hy'] at h; exact h.symm)
      | (simp only [hy'] at h; exact h.symm)
      | simp_all
  have hd : Dense (Set.range f) := Dense.mono hsub (U.isOpen.dense hUne)
  have hcl : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← hcl.closure_eq]
  exact hd.closure_eq
