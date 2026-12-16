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

/-- `f` exhibits `X` as a closed, surjective topological quotient of `Y`: the base
map is surjective, closed, and a subset of `X` is closed iff its preimage is. -/
def IsClosedTopQuotient {X Y : Scheme.{0}} (f : Y ⟶ X) : Prop :=
  Function.Surjective f.base ∧ IsClosedMap f.base ∧
    ∀ S : Set X, IsClosed S ↔ IsClosed (f.base ⁻¹' S)

/-- Every variety over a perfect field of positive characteristic is a closed,
surjective, topological-quotient image of a smooth integral variety: the Zariski
topology of an arbitrary characteristic `p` variety is the quotient topology
coming from a smooth one. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsClosedTopQuotient f

-- @@ Proof
open AlgebraicGeometry CategoryTheory

/-- The underlying map of points of an isomorphism of schemes is surjective. -/
lemma base_surjective_of_isIso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    Function.Surjective f.base := by
  intro y
  refine ⟨(inv f).base y, ?_⟩
  have h := congrArg (fun g : Y ⟶ Y => g.base y) (IsIso.inv_hom_id f)
  first
    | simpa using h
    | simpa using h.symm
    | exact h

/-- If `f` restricts to an isomorphism over an open `U`, then `U` is contained in the
set-theoretic image of `f`. -/
lemma opens_subset_range_of_isIso {X Y : Scheme.{0}} (f : Y ⟶ X) (U : X.Opens)
    (h : IsIso (morphismRestrict f U)) : (U : Set X) ⊆ Set.range f.base := by
  have := h
  intro x hx
  obtain ⟨y, hy⟩ := base_surjective_of_isIso (morphismRestrict f U) ⟨x, hx⟩
  refine ⟨y.1, ?_⟩
  have h2 := morphismRestrict_base_coe f U y
  rw [hy] at h2
  simpa using h2.symm

/-- A universally closed morphism of schemes has closed underlying map. -/
lemma isClosedMap_base_of_universallyClosed {X Y : Scheme.{0}} (f : Y ⟶ X)
    [UniversallyClosed f] : IsClosedMap f.base := by
  have h : UniversallyClosed f := inferInstance
  rw [universallyClosed_eq] at h
  exact MorphismProperty.universally_le (topologically @IsClosedMap) f h

theorem main : Hypothesis → Result := by
  intro H k _i1 _i2 p hp hchar X sX hX hft hqc hsep
  obtain ⟨Y, sY, f, hY, hsm, hcomp, hproper, hbir⟩ :=
    H k p hp hchar X sX hX hft hqc hsep
  obtain ⟨U, hUne, hiso⟩ := hbir
  have := hX
  have := hproper
  have : UniversallyClosed f := inferInstance
  -- continuity of the underlying map
  have hcont : Continuous f.base := f.continuous
  -- properness gives a closed map of topological spaces
  have hclosed : IsClosedMap f.base := isClosedMap_base_of_universallyClosed f
  have hrangeClosed : IsClosed (Set.range f.base) := by
    have h0 := hclosed Set.univ isClosed_univ
    rwa [Set.image_univ] at h0
  -- birationality gives a nonempty open inside the image
  have hsub : (U : Set X) ⊆ Set.range f.base := opens_subset_range_of_isIso f U hiso
  have : IrreducibleSpace X := inferInstance
  have hdense : Dense (U : Set X) := U.isOpen.dense hUne
  have hrange : Set.range f.base = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hdense.closure_eq]
    exact hrangeClosed.closure_subset_iff.mpr hsub
  have hsurj : Function.Surjective f.base := by
    intro x
    have hx : x ∈ Set.range f.base := by rw [hrange]; trivial
    exact hx
  refine ⟨Y, sY, f, hY, hsm, hcomp, hsurj, hclosed, ?_⟩
  intro S
  constructor
  · intro hS
    exact hS.preimage hcont
  · intro hS
    have h1 := hclosed _ hS
    rwa [Set.image_preimage_eq _ hsurj] at h1
