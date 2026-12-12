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

/-- Every variety over a perfect field of characteristic `p` is the image of a smooth
integral variety under a proper surjective morphism that is an isomorphism over a dense
open subset. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧
          AlgebraicGeometry.Surjective f ∧
          ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (morphismRestrict f U)

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem surjective_of_proper_of_isIso_restrict {X Y : Scheme.{0}} [IrreducibleSpace X]
    (f : Y ⟶ X) [IsProper f] (U : X.Opens) (hne : (U : Set X).Nonempty)
    [IsIso (morphismRestrict f U)] : AlgebraicGeometry.Surjective f := by
  refine ⟨?_⟩
  have hd : Dense (U : Set X) := U.isOpen.dense hne
  have hg : Function.Surjective (morphismRestrict f U).base := by
    first
    | exact (inferInstance : AlgebraicGeometry.Surjective (morphismRestrict f U)).surj
    | exact (TopCat.homeoOfIso
        (Scheme.forgetToTop.mapIso (asIso (morphismRestrict f U)))).surjective
    | (intro q
       exact ⟨(inv (morphismRestrict f U)).base q, by
         rw [← Scheme.comp_base_apply]; simp⟩)
  have hsub : (U : Set X) ⊆ Set.range f.base := by
    intro x hx
    obtain ⟨⟨y, hy'⟩, hy⟩ := hg (⟨x, hx⟩ : U)
    refine ⟨y, ?_⟩
    have h := congrArg (fun z : U => (z : X)) hy
    first
    | exact (morphismRestrict_base_coe f U ⟨y, hy'⟩).symm.trans h
    | simpa [morphismRestrict_base_coe] using h
    | simpa using h
  have hcl : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  intro x
  have hx : x ∈ closure (U : Set X) := by
    rw [hd.closure_eq]; exact Set.mem_univ x
  exact closure_minimal hsub hcl hx

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, hY, hS, hcomm, hP, U, hne, hiso⟩ := H k p hp hc X sX hX h1 h2 h3
  haveI := hX
  haveI := hP
  haveI := hiso
  have hdense : Dense (U : Set X) := U.isOpen.dense hne
  have hsurj : AlgebraicGeometry.Surjective f :=
    surjective_of_proper_of_isIso_restrict f U hne
  exact ⟨Y, sY, f, hY, hS, hcomm, hP, hsurj, U, hdense, hiso⟩

theorem reverse : Result → Hypothesis := by
  intro R k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, hY, hS, hcomm, hP, _, U, hd, hiso⟩ := R k p hp hc X sX hX h1 h2 h3
  refine ⟨Y, sY, f, hY, hS, hcomm, hP, ?_⟩
  show ∃ V : X.Opens, (V : Set X).Nonempty ∧ IsIso (morphismRestrict f V)
  refine ⟨U, ?_, hiso⟩
  first
  | exact @Dense.nonempty _ _ hX.nonempty _ hd
  | (haveI := hX; exact hd.nonempty)
