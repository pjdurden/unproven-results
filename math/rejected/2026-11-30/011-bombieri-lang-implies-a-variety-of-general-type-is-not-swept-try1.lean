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

/-- Bombieri-Lang consequence: a positive dimensional smooth proper variety of general type
over a number field `K` is not swept out by images of `K`-schemes with Zariski dense
`K`-rational points, for families of any size. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (ι : Type) (Y : ι → Scheme.{0}) (fY : ∀ i, Y i ⟶ Spec (CommRingCat.of K))
      (g : ∀ i, Y i ⟶ X),
      (∀ i, g i ≫ f = fY i) → (∀ i, Dense (rationalPoints (fY i))) →
      ¬ Dense (⋃ i, Set.range (fun y : Y i => g i y))

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem ratPt_map {K : Type} [Field K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (fY : Y ⟶ Spec (CommRingCat.of K))
    (g : Y ⟶ X) (hg : g ≫ f = fY) (y : Y) (hy : y ∈ rationalPoints fY) :
    g y ∈ rationalPoints f := by
  obtain ⟨s, hs, p, hp⟩ := hy
  show ∃ t : Spec (CommRingCat.of K) ⟶ X, t ≫ f = 𝟙 _ ∧ ∃ q, t q = g y
  refine ⟨s ≫ g, ?_, p, ?_⟩
  · rw [Category.assoc, hg, hs]
  · subst hp
    first
      | rfl
      | simp
      | exact Scheme.comp_base_apply s g p

theorem closure_sub {K : Type} [Field K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (fY : Y ⟶ Spec (CommRingCat.of K))
    (g : Y ⟶ X) (hg : g ≫ f = fY) (hd : Dense (rationalPoints fY)) :
    Set.range (fun y : Y => g y) ⊆ closure (rationalPoints f) := by
  rintro _ ⟨y, rfl⟩
  have hc : Continuous (fun y : Y => g y) := by
    first
      | exact g.continuous
      | exact g.base.hom.continuous
      | exact g.base.continuous
      | exact g.base.hom.2
      | fun_prop
      | continuity
  have h1 : y ∈ closure (rationalPoints fY) := by
    rw [hd.closure_eq]
    exact Set.mem_univ y
  have h2 : (fun y : Y => g y) '' closure (rationalPoints fY) ⊆
      closure ((fun y : Y => g y) '' rationalPoints fY) :=
    image_closure_subset_closure_image hc
  have h3 : (fun y : Y => g y) '' rationalPoints fY ⊆ rationalPoints f := by
    rintro _ ⟨z, hz, rfl⟩
    exact ratPt_map f fY g hg z hz
  exact closure_mono h3 (h2 ⟨y, h1, rfl⟩)

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro K _ _ X _ f hsm hpr hgt ι Y fY g hg hY hdense
  apply H K X f hsm hpr hgt
  have hsub : (⋃ i, Set.range (fun y : Y i => g i y)) ⊆ closure (rationalPoints f) :=
    Set.iUnion_subset fun i => closure_sub f (fY i) (g i) (hg i) (hY i)
  first
    | exact dense_closure.mp (hdense.mono hsub)
    | exact (hdense.mono hsub).of_closure

theorem reverse : Result → Hypothesis := by
  intro R
  unfold Result at R
  unfold Hypothesis
  intro K _ _ X _ f hsm hpr hgt hd
  refine R K X f hsm hpr hgt Unit (fun _ => X) (fun _ => f) (fun _ => 𝟙 X)
    (fun _ => Category.id_comp f) (fun _ => hd) ?_
  have hu : ∀ x : X, x ∈ (⋃ _i : Unit, Set.range (fun y : X => (𝟙 X : X ⟶ X) y)) :=
    fun x => Set.mem_iUnion.mpr ⟨(), x, by first | rfl | simp⟩
  exact dense_univ.mono (fun x _ => hu x)
