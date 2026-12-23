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

/-- Every variety over a perfect field of positive characteristic is the image of
a smooth integral variety under a proper surjective morphism over `k`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧ Surjective f

-- @@ Proof
open AlgebraicGeometry CategoryTheory

lemma open_subset_range {X Y : Scheme.{0}} (f : Y ⟶ X) (U : X.Opens)
    [IsIso (morphismRestrict f U)] : (U : Set X) ⊆ Set.range f.base := by
  intro x hx
  obtain ⟨y, rfl⟩ : x ∈ Set.range U.ι.base := by
    first
    | (rw [Scheme.Opens.range_ι]; exact hx)
    | simpa using hx
    | exact ⟨⟨x, hx⟩, rfl⟩
  have hz : (morphismRestrict f U).base ((inv (morphismRestrict f U)).base y) = y := by
    first
    | exact congrArg (fun h => h.base y) (IsIso.inv_hom_id (morphismRestrict f U))
    | simp
  have h := morphismRestrict_ι f U
  have key := congrArg (fun g => g.base ((inv (morphismRestrict f U)).base y)) h
  refine ⟨(f ⁻¹ᵁ U).ι.base ((inv (morphismRestrict f U)).base y), ?_⟩
  first
  | exact key.symm.trans (congrArg (fun t => U.ι.base t) hz)
  | calc f.base ((f ⁻¹ᵁ U).ι.base ((inv (morphismRestrict f U)).base y))
          = ((f ⁻¹ᵁ U).ι ≫ f).base ((inv (morphismRestrict f U)).base y) := rfl
      _ = ((morphismRestrict f U) ≫ U.ι).base ((inv (morphismRestrict f U)).base y) :=
          key.symm
      _ = U.ι.base ((morphismRestrict f U).base
            ((inv (morphismRestrict f U)).base y)) := rfl
      _ = U.ι.base y := by rw [hz]

lemma range_eq_univ_of_birational {X Y : Scheme.{0}} [IrreducibleSpace X] (f : Y ⟶ X)
    [UniversallyClosed f] (U : X.Opens) (hne : (U : Set X).Nonempty)
    [IsIso (morphismRestrict f U)] : Set.range f.base = Set.univ := by
  have hcl : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  have hd : Dense (U : Set X) := U.isOpen.dense hne
  have hsub := open_subset_range f U
  have hc : closure (U : Set X) ⊆ Set.range f.base := closure_minimal hsub hcl
  rw [hd.closure_eq] at hc
  exact Set.eq_univ_of_univ_subset hc

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, hY, hsm, hcomp, hprop, U, hne, hiso⟩ :=
    H k p hp hc X sX hX h1 h2 h3
  refine ⟨Y, sY, f, hY, hsm, hcomp, hprop, ?_⟩
  have := hX
  have := hprop
  have := hiso
  have huc : UniversallyClosed f := inferInstance
  have hr := range_eq_univ_of_birational f U hne
  exact ⟨fun x => Set.eq_univ_iff_forall.mp hr x⟩
