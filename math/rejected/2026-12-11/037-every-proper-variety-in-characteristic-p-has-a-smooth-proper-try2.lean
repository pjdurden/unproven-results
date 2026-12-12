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

/-- Every proper variety over a perfect field of characteristic `p > 0` is the
surjective image of a smooth proper integral `k`-scheme under a `k`-morphism
that is an isomorphism over a nonempty open subset. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      UniversallyClosed sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          Surjective f ∧ IsBirationalMorphism f

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem surj_of_birational {X Y : Scheme.{0}} [IsIntegral X] (f : Y ⟶ X)
    [UniversallyClosed f] (h : IsBirationalMorphism f) : Surjective f := by
  obtain ⟨U, hne, hiso⟩ := h
  have hsurjU : Function.Surjective (morphismRestrict f U).base := by
    first
    | exact (inferInstance : Surjective (morphismRestrict f U)).surj
    | (intro z
       refine ⟨(inv (morphismRestrict f U)).base z, ?_⟩
       rw [← Scheme.comp_base_apply, IsIso.inv_hom_id]; rfl)
  have hsub : (U : Set X) ⊆ Set.range f.base := by
    intro x hx
    obtain ⟨y, hy⟩ := hsurjU (⟨x, hx⟩ : U)
    first
    | (refine ⟨y.1, ?_⟩
       rw [← morphismRestrict_base_coe f U y, hy])
    | (refine ⟨y.1, ?_⟩
       have := congrArg Subtype.val hy
       simpa [morphismRestrict_base_coe] using this)
    | (refine ⟨(f ⁻¹ᵁ U).ι.base y, ?_⟩
       have := congrArg Subtype.val hy
       simpa [morphismRestrict_base_coe] using this)
  have hdense : Dense (U : Set X) := by
    first
    | exact U.isOpen.dense hne
    | (rw [dense_iff_inter_open]
       intro V hV hVne
       have h := (PreirreducibleSpace.isPreirreducible_univ (X := X)) V U hV U.isOpen
         (by simpa using hVne) (by simpa using hne)
       simpa using h)
  have hclosed : IsClosed (Set.range f.base) := by
    first
    | exact f.isClosedMap.isClosed_range
    | exact (Scheme.Hom.isClosedMap f).isClosed_range
  have huniv : Set.range f.base = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hdense.closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  first
  | exact ⟨Set.range_eq_univ.mp huniv⟩
  | exact ⟨fun x => by
      have hx : x ∈ Set.range f.base := huniv ▸ Set.mem_univ x
      exact hx⟩

theorem main : Hypothesis → Result := by
  intro H k _ _ p hp hc X sX hX h1 h2 h3 h4
  obtain ⟨Y, sY, f, hY, hsm, hfs, hf, hbir⟩ := H k p hp hc X sX hX h1 h2 h3
  haveI : IsProper sX := by
    first
    | infer_instance
    | (constructor <;> infer_instance)
    | exact ⟨⟩
  haveI := hf
  haveI := hX
  have hpY : IsProper sY := by
    rw [← hfs]
    first
    | infer_instance
    | exact MorphismProperty.comp_mem @IsProper f sX ‹IsProper f› ‹IsProper sX›
  exact ⟨Y, sY, f, hY, hsm, hpY, hfs, surj_of_birational f hbir, hbir⟩
