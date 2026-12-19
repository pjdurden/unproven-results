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

/-- Every variety over a perfect field of characteristic `p > 0` is the image of a smooth
`k`-variety under a proper surjective `k`-morphism that is an isomorphism over a nonempty
open subset of `X`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (U : X.Opens),
        IsIntegral Y ∧ Smooth sY ∧ LocallyOfFiniteType sY ∧ QuasiCompact sY ∧
        IsSeparated sY ∧ f ≫ sX = sY ∧ IsProper f ∧ Surjective f ∧
        (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U)

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem surjective_of_proper_of_isIso_restrict {X Y : Scheme.{0}} [IsIntegral X]
    (f : Y ⟶ X) [IsProper f] (U : X.Opens) (hU : (U : Set X).Nonempty)
    [IsIso (morphismRestrict f U)] : Surjective f := by
  have hg : Function.Surjective (morphismRestrict f U).base := by
    first
    | exact (inferInstance : Surjective (morphismRestrict f U)).surj
    | exact (MorphismProperty.of_isIso @Surjective (morphismRestrict f U)).surj
    | exact (ConcreteCategory.bijective_of_isIso (morphismRestrict f U).base).2
    | exact (TopCat.homeoOfIso
        (Scheme.forgetToTop.mapIso (asIso (morphismRestrict f U)))).surjective
  have hsub : (U : Set X) ⊆ Set.range f.base := by
    intro x hx
    obtain ⟨z, hz⟩ := hg ⟨x, hx⟩
    have h : (morphismRestrict f U ≫ U.ι).base z ∈ Set.range f.base := by
      rw [morphismRestrict_ι]
      first
      | exact ⟨_, rfl⟩
      | exact ⟨_, (Scheme.comp_base_apply _ _ _).symm⟩
      | simp
    have h' : U.ι.base ((morphismRestrict f U).base z) ∈ Set.range f.base := by
      first
      | exact h
      | simpa using h
    rw [hz] at h'
    first
    | exact h'
    | simpa using h'
  have hcl : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  have hd : Dense (U : Set X) := by
    first
    | exact U.isOpen.dense hU
    | exact IsOpen.dense U.isOpen hU
    | exact dense_iff_inter_open.mpr
        (fun V hV hVne => nonempty_preirreducible_inter hV U.isOpen hVne hU)
  have hrange : Set.range f.base = Set.univ := by
    have h1 : closure (U : Set X) ⊆ Set.range f.base := hcl.closure_subset_iff.mpr hsub
    rw [hd.closure_eq] at h1
    exact Set.eq_univ_of_univ_subset h1
  exact ⟨Set.range_eq_univ.mp hrange⟩

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro k _ _ p hp hc X sX hX h1 h2 h3
  haveI := hX
  haveI := h1
  haveI := h2
  haveI := h3
  obtain ⟨Y, sY, f, hY, hsm, hcomp, hprop, hb⟩ := H k p hp hc X sX hX h1 h2 h3
  obtain ⟨U, hU, hiso⟩ := hb
  haveI := hprop
  haveI := hiso
  have hS : Surjective f := surjective_of_proper_of_isIso_restrict f U hU
  subst hcomp
  have hL : LocallyOfFiniteType (f ≫ sX) := by
    first
    | infer_instance
    | exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hQ : QuasiCompact (f ≫ sX) := by
    first
    | infer_instance
    | exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hSep : IsSeparated (f ≫ sX) := by
    first
    | infer_instance
    | exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  exact ⟨Y, f ≫ sX, f, U, hY, hsm, hL, hQ, hSep, rfl, hprop, hS, hU, hiso⟩

theorem reverse : Result → Hypothesis := by
  intro R
  unfold Hypothesis
  intro k _ _ p hp hc X sX hX h1 h2 h3
  obtain ⟨Y, sY, f, U, hY, hsm, _, _, _, hcomp, hprop, _, hU, hiso⟩ :=
    R k p hp hc X sX hX h1 h2 h3
  exact ⟨Y, sY, f, hY, hsm, hcomp, hprop, U, hU, hiso⟩
