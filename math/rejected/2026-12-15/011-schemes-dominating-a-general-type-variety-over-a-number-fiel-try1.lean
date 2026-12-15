-- @@ Hyp
open AlgebraicGeometry CategoryTheory

/-- With `O` a local ring inside the function field `F` of a smooth variety over `K`, and `r` a
transcendence basis of `F` over `K`, the rational pluricanonical form `h (dr_1 ∧ ... ∧ dr_d)^m`
is regular at `O`: it equals `a (du_1 ∧ ... ∧ du_d)^m` with `a` and all `u_i` in `O`. -/
def IsRegularPluriform (K : Type) {F : Type} [CommRing K] [CommRing F] [Algebra K F]
    (O : Subring F) {d : ℕ} (m : ℕ) (r : Fin d → F) (h : F) : Prop :=
  ∃ (a : F) (u : Fin d → F) (c : F), a ∈ O ∧ (∀ i, u i ∈ O) ∧
    ExteriorAlgebra.ιMulti F d (fun i => KaehlerDifferential.D K F (u i)) =
      c • ExteriorAlgebra.ιMulti F d (fun i => KaehlerDifferential.D K F (r i)) ∧
    h = a * c ^ m

/-- Positive dimension and maximal Kodaira dimension, for a function field `F` over `K` with a
family of local rings: for some `m > 0` there are global sections of the `m`-th power of
the canonical bundle whose ratios form a transcendence basis of `F` over `K`. -/
def HasMaximalKodairaDim (K F : Type) [CommRing K] [CommRing F] [Algebra K F]
    {I : Type} (O : I → Subring F) : Prop :=
  ∃ (d m : ℕ) (r : Fin d → F) (h : F), 0 < d ∧ 0 < m ∧ IsTranscendenceBasis K r ∧ h ≠ 0 ∧
    ∀ x : I, IsRegularPluriform K (O x) m r h ∧
      ∀ i : Fin d, IsRegularPluriform K (O x) m r (r i * h)

/-- The structure map from the base field to a stalk. -/
def baseToStalk {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (x : X) : K →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ x (by first | trivial | simp)).hom

/-- A (smooth proper integral, positive dimensional) `K`-scheme is of general type. -/
def IsGeneralType {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)) : Prop :=
  @HasMaximalKodairaDim K X.functionField _ _ (baseToStalk f (genericPoint X)).toAlgebra
    X (fun x => (algebraMap (X.presheaf.stalk x) X.functionField).range)

/-- The set of points of `X` that are images of `K`-rational points. -/
def rationalPoints {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) : Set X :=
  {x | ∃ s : Spec (CommRingCat.of K) ⟶ X, s ≫ f = 𝟙 _ ∧ ∃ p, s p = x}

/-- Bombieri-Lang: rational points on a positive dimensional variety of general type over a
number field are not Zariski dense. -/
def Hypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ¬ Dense (rationalPoints f)

-- @@ Stmt
open AlgebraicGeometry CategoryTheory

/-- A morphism of schemes is dominant when its image is Zariski dense. -/
def HasDenseImage {X Y : Scheme.{0}} (g : Y ⟶ X) : Prop :=
  Dense (Set.range (fun y : Y => g y))

/-- Non-density of rational points propagates upward: any `K`-scheme `Y` admitting a dominant
`K`-morphism to a smooth proper integral `K`-scheme of general type has non-dense rational
points, whatever the singularities, dimension or non-properness of `Y`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X Y : Scheme.{0})
    [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    HasDenseImage g → ¬ Dense (rationalPoints (g ≫ f))

-- @@ Proof
open AlgebraicGeometry CategoryTheory

/-- A continuous map with dense range carries dense sets to dense sets. -/
theorem dense_image_of_denseRange {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) (hr : Dense (Set.range f)) {s : Set α} (hs : Dense s) :
    Dense (f '' s) := by
  have h1 : Set.range f ⊆ closure (f '' s) := by
    rintro _ ⟨x, rfl⟩
    rw [mem_closure_iff]
    intro U hU hxU
    have hUo : IsOpen (f ⁻¹' U) := by
      first
        | exact hU.preimage hf
        | exact hf.isOpen_preimage _ hU
    obtain ⟨z, hzU, hzs⟩ := (mem_closure_iff.1 (hs x)) (f ⁻¹' U) hUo hxU
    exact ⟨f z, hzU, z, hzs, rfl⟩
  have h2 : closure (Set.range f) ⊆ closure (f '' s) := closure_minimal h1 isClosed_closure
  intro y
  exact h2 (hr y)

/-- Rational points push forward along a morphism over the base. -/
theorem image_rationalPoints_subset {K : Type} [Field K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X) :
    (fun y : Y => g y) '' rationalPoints (g ≫ f) ⊆ rationalPoints f := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨s, hs, p, hp⟩ := hy
  refine ⟨s ≫ g, ?_, p, ?_⟩
  · rw [Category.assoc]
    exact hs
  · show (s ≫ g) p = g y
    have h2 : (s ≫ g) p = g (s p) := by
      first
        | rfl
        | simp
        | aesop
    rw [h2, hp]

theorem main : Hypothesis → Result := by
  intro H K _ _ X Y _ f g hsm hpr hgt hdom hdense
  refine H K X f hsm hpr hgt ?_
  have hcont : Continuous (fun y : Y => g y) := by
    first
      | exact g.base.hom.continuous
      | exact g.base.continuous
      | exact g.continuous
      | fun_prop
      | continuity
  exact (dense_image_of_denseRange hcont hdom hdense).mono
    (image_rationalPoints_subset f g)

theorem reverse : Result → Hypothesis := by
  intro R K _ _ X _ f hsm hpr hgt
  have hd : HasDenseImage (𝟙 X) := by
    have h : Set.range (fun x : X => (𝟙 X) x) = Set.univ :=
      Set.eq_univ_of_forall fun x => ⟨x, by first | rfl | simp⟩
    show Dense (Set.range (fun x : X => (𝟙 X) x))
    rw [h]
    exact dense_univ
  have h2 := R K X X f (𝟙 X) hsm hpr hgt hd
  first
    | (rw [Category.id_comp] at h2; exact h2)
    | simpa using h2
