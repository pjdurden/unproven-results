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

/-- A smooth proper integral variety of general type over a number field is never the dominant
image of a `K`-scheme whose `K`-rational points are Zariski dense. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of K)) (φ : Y ⟶ X), φ ≫ f = g →
      Dense (rationalPoints g) → ¬ Dense (Set.range (fun y : Y => φ y))

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem image_rationalPoints_subset {K : Type} [Field K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ Spec (CommRingCat.of K)) (φ : Y ⟶ X)
    (hφ : φ ≫ f = g) :
    (fun y : Y => φ y) '' rationalPoints g ⊆ rationalPoints f := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  simp only [rationalPoints, Set.mem_setOf_eq] at hy ⊢
  obtain ⟨s, hs1, p, rfl⟩ := hy
  refine ⟨s ≫ φ, ?_, p, ?_⟩
  · rw [Category.assoc, hφ, hs1]
  · first
      | rfl
      | simp
      | exact Scheme.comp_base_apply s φ p

theorem hom_continuous {X Y : Scheme.{0}} (φ : Y ⟶ X) :
    Continuous (fun y : Y => φ y) := by
  first
    | exact φ.continuous
    | exact φ.base.hom.continuous
    | exact φ.base.continuous
    | exact φ.base.hom.2
    | fun_prop
    | continuity

theorem main : Hypothesis → Result := by
  intro H K _ _ X _ f hsm hpr hgt Y g φ hφ hY hdom
  apply H K X f hsm hpr hgt
  have hsub := image_rationalPoints_subset f g φ hφ
  have hcont := hom_continuous φ
  have himg : Dense ((fun y : Y => φ y) '' rationalPoints g) := by
    first
      | exact DenseRange.dense_image hdom hcont hY
      | exact hdom.dense_image hcont hY
  exact Dense.mono hsub himg

theorem reverse : Result → Hypothesis := by
  intro R K _ _ X _ f hsm hpr hgt hd
  refine R K X f hsm hpr hgt X f (𝟙 X) (Category.id_comp f) hd ?_
  have huniv : Set.range (fun y : X => (𝟙 X : X ⟶ X) y) = Set.univ :=
    Set.eq_univ_of_forall (fun y => ⟨y, by first | rfl | simp⟩)
  rw [huniv]
  exact dense_univ
