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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- For a smooth proper integral variety `X` of general type over a number field `K` and any
nonempty `K`-scheme `Z`, the `K`-rational points of `X ×_K Z` are not Zariski dense. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (Z : Scheme.{0}) (g : Z ⟶ Spec (CommRingCat.of K)), Nonempty Z →
      ¬ Dense (rationalPoints (pullback.fst f g ≫ f))

-- @@ Proof
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem spec_field_points_eq (K : Type) [Field K] (a b : Spec (CommRingCat.of K)) : a = b :=
  Subsingleton.elim a b

theorem main : Hypothesis → Result := by
  intro H K _ _ X _ f hsm hpr hgt Z g hZ hd
  apply H K X f hsm hpr hgt
  obtain ⟨z⟩ := hZ
  have hsurj : ∀ x : X, ∃ w, pullback.fst f g w = x := by
    intro x
    obtain ⟨w, hw, -⟩ :=
      Scheme.Pullback.exists_preimage_pullback x z (spec_field_points_eq K _ _)
    exact ⟨w, hw⟩
  have hc : Continuous (pullback.fst f g) := by
    first
    | exact Scheme.Hom.continuous _
    | exact (pullback.fst f g).base.hom.continuous
    | fun_prop
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  obtain ⟨w, rfl⟩ := hsurj x
  have hmem : w ∈ closure (rationalPoints (pullback.fst f g ≫ f)) := by
    rw [hd.closure_eq]; trivial
  have h1 : pullback.fst f g w ∈
      closure (pullback.fst f g '' rationalPoints (pullback.fst f g ≫ f)) :=
    image_closure_subset_closure_image hc (Set.mem_image_of_mem _ hmem)
  refine closure_mono ?_ h1
  rintro _ ⟨y, ⟨s, hs, p, rfl⟩, rfl⟩
  refine ⟨s ≫ pullback.fst f g, ?_, p, ?_⟩
  · rw [Category.assoc]; exact hs
  · first | rfl | simp
