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

/-- Bombieri-Lang consequence: on a positive dimensional smooth proper variety of general type
over a number field, in every nonempty affine chart `U` there is a function `s` on `U`, not
vanishing identically (its basic open is nonempty), which vanishes at every `K`-rational point
lying in `U`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ U : X.Opens, IsAffineOpen U → (U : Set X).Nonempty →
      ∃ s : Γ(X, U), X.basicOpen s ≠ ⊥ ∧
        ∀ x ∈ rationalPoints f, x ∈ U → x ∉ X.basicOpen s

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro hyp K _ _ X _ f hs hp hg U hU hne
  have hnd : ¬ Dense (rationalPoints f) := hyp K X f hs hp hg
  have hV : ((closure (rationalPoints f))ᶜ : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    apply hnd
    rw [dense_iff_closure_eq]
    first
    | exact Set.compl_empty_iff.mp h
    | exact compl_eq_bot.mp h
  obtain ⟨y, hyU, hyZ⟩ : ((U : Set X) ∩ (closure (rationalPoints f))ᶜ).Nonempty := by
    first
    | exact nonempty_preirreducible_inter U.isOpen isClosed_closure.isOpen_compl hne hV
    | (obtain ⟨y, -, hy⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := X)) _ _
          U.isOpen isClosed_closure.isOpen_compl (by simpa using hne) (by simpa using hV)
       exact ⟨y, hy⟩)
  let W : X.Opens := ⟨(closure (rationalPoints f))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨s, hsW, hys⟩ := hU.exists_basicOpen_le (V := W) ⟨y, hyZ⟩ hyU
  refine ⟨s, ?_, ?_⟩
  · intro h
    have hy : y ∈ X.basicOpen s := hys
    rw [h] at hy
    first
    | simpa using hy
    | exact hy
  · intro x hx _ hxs
    have h2 : x ∈ (closure (rationalPoints f))ᶜ := hsW hxs
    exact h2 (subset_closure hx)
