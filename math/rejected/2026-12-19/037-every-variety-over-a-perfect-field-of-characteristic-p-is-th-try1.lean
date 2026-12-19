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
smooth integral `k`-scheme under a proper surjective `k`-morphism. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧ Surjective f

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem surjective_of_proper_birational {X Y : Scheme.{0}} (hX : IsIntegral X)
    (f : Y ⟶ X) (hf : IsProper f) (hb : IsBirationalMorphism f) : Surjective f := by
  obtain ⟨U, hne, hiso⟩ := hb
  haveI := hX
  haveI := hf
  haveI := hiso
  have hcl : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  have hsub : (U : Set X) ⊆ Set.range f.base := by
    intro x hx
    obtain ⟨y, hy⟩ := Surjective.surj (f := f ∣_ U) ⟨x, hx⟩
    refine ⟨y.1, ?_⟩
    first
      | exact (morphismRestrict_base_coe f U y).symm.trans (congrArg Subtype.val hy)
      | (have e := morphismRestrict_base_coe f U y; rw [hy] at e; exact e.symm)
      | (have e := morphismRestrict_base_coe f U y; simp only [hy] at e; exact e.symm)
      | (rw [← morphismRestrict_base_coe, hy])
      | simp [← morphismRestrict_base_coe, hy]
  have hd : Dense (U : Set X) := U.isOpen.dense hne
  constructor
  intro x
  have hx : x ∈ closure (U : Set X) := by
    rw [hd.closure_eq]
    exact Set.mem_univ x
  exact hcl.closure_subset_iff.mpr hsub hx

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, hY, hsm, hcomp, hprop, hbir⟩ := H k p hp hc X sX hX h1 h2 h3
  exact ⟨Y, sY, f, hY, hsm, hcomp, hprop,
    surjective_of_proper_birational hX f hprop hbir⟩
