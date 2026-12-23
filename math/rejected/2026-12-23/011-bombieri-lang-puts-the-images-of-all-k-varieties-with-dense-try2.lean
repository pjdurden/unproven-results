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

/-- Points of `X` lying on the image of some `K`-morphism from a `K`-scheme whose rational
points are Zariski dense (rational curves, positive rank elliptic curves, etc.). -/
def specialLocus {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) :
    Set X :=
  {x | ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
    g ≫ f = fY ∧ Dense (rationalPoints fY) ∧ ∃ y, g y = x}

/-- On a smooth proper variety of general type over a number field, all images of
`K`-varieties with dense `K`-points lie in a single proper Zariski closed subset. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ specialLocus f ⊆ Z

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  intro hyp K _ _ X _ f hs hp hg
  refine ⟨closure (rationalPoints f), isClosed_closure, ?_, ?_⟩
  · intro h
    exact hyp K X f hs hp hg (dense_iff_closure_eq.mpr h)
  · intro x hx
    simp only [specialLocus, Set.mem_setOf_eq] at hx
    obtain ⟨Y, fY, g, hgf, hd, y, rfl⟩ := hx
    have hcont : Continuous (fun y : Y => g y) := by
      first
      | exact g.continuous
      | exact g.base.hom.continuous
      | exact g.base.continuous
      | exact g.base.2
      | fun_prop
    have hsub : (fun y : Y => g y) '' rationalPoints fY ⊆ rationalPoints f := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hw
      simp only [rationalPoints, Set.mem_setOf_eq] at hz ⊢
      obtain ⟨s, hs1, p, rfl⟩ := hz
      refine ⟨s ≫ g, ?_, p, ?_⟩
      · rw [Category.assoc, hgf, hs1]
      · first | rfl | simp
    have hy : y ∈ closure (rationalPoints fY) := by
      rw [hd.closure_eq]
      exact Set.mem_univ y
    have hmem : (fun y : Y => g y) y ∈ closure ((fun y : Y => g y) '' rationalPoints fY) :=
      image_closure_subset_closure_image hcont ⟨y, hy, rfl⟩
    exact closure_mono hsub hmem
