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

/-- No `K`-scheme with Zariski dense `K`-points dominates a variety of general type over a
number field `K`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)) (e : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
    g ≫ f = e → AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f →
      IsGeneralType f → Dense (rationalPoints e) →
        ¬ Dense (Set.range (fun y : Y => g y))

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem dense_image_of_denseRange {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {φ : α → β} (hc : Continuous φ) (hr : Dense (Set.range φ)) {s : Set α} (hs : Dense s) :
    Dense (φ '' s) := by
  rw [dense_iff_closure_eq] at hr hs ⊢
  apply Set.eq_univ_of_univ_subset
  rw [← hr]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨a, rfl⟩
  apply image_closure_subset_closure_image hc
  exact ⟨a, by rw [hs]; exact Set.mem_univ a, rfl⟩

theorem image_subset {K : Type} [Field K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (e : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (hg : g ≫ f = e) :
    (fun y : Y => g y) '' rationalPoints e ⊆ rationalPoints f := by
  rintro _ ⟨y, ⟨s, hs, p, rfl⟩, rfl⟩
  refine ⟨s ≫ g, ?_, p, ?_⟩
  · rw [Category.assoc, hg, hs]
  · first
      | rfl
      | simp [Scheme.comp_base_apply]
      | simp

theorem hom_continuous {X Y : Scheme.{0}} (g : Y ⟶ X) :
    Continuous (fun y : Y => g y) := by
  first
    | exact g.continuous
    | exact g.base.hom.continuous
    | exact g.base.continuous
    | exact g.base.2
    | fun_prop
    | continuity

theorem main : Hypothesis → Result := by
  intro H K _ _ X Y _ f e g hg hs hp hgt hd hdom
  apply H K X f hs hp hgt
  exact (dense_image_of_denseRange (hom_continuous g) hdom hd).mono (image_subset f e g hg)

theorem reverse : Result → Hypothesis := by
  intro R K _ _ X _ f hs hp hgt hd
  refine R K X X f f (𝟙 X) (Category.id_comp f) hs hp hgt hd ?_
  have hu : Set.range (fun y : X => (𝟙 X : X ⟶ X) y) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨x, by first | rfl | simp⟩
  rw [hu]
  exact dense_univ
