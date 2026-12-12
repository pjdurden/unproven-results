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

/-- `X` is a curve: every irreducible closed subset other than `X` itself is at most a point. -/
def IsCurve (X : Scheme.{0}) : Prop :=
  ∀ Z : Set X, IsClosed Z → IsIrreducible Z → Z ≠ Set.univ → Z.Subsingleton

/-- A smooth proper curve of general type over a number field has finitely many rational points. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      IsCurve X → (rationalPoints f).Finite

-- @@ Proof
open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- In a Noetherian space whose proper irreducible closed subsets are at most points,
every non-dense set is finite. -/
theorem finite_of_curve {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    (hc : ∀ Z : Set T, IsClosed Z → IsIrreducible Z → Z ≠ Set.univ → Z.Subsingleton)
    {S : Set T} (hS : ¬ Dense S) : S.Finite := by
  have hZ : closure S ≠ Set.univ := fun h => hS (dense_iff_closure_eq.mpr h)
  obtain ⟨C, hCf, hCc, hCi, hCeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := S))
  have hfin : (closure S).Finite := by
    rw [hCeq]
    refine hCf.sUnion ?_
    intro t ht
    have hsub : t ⊆ closure S := by
      rw [hCeq]
      exact Set.subset_sUnion_of_mem ht
    have hne : t ≠ Set.univ := by
      intro h
      apply hZ
      rw [h] at hsub
      exact Set.eq_univ_of_univ_subset hsub
    exact (hc t (hCc t ht) (hCi t ht) hne).finite
  exact hfin.subset subset_closure

theorem main : Hypothesis → Result := by
  intro H K _ _ X _ _ f hs hp hg hc
  exact finite_of_curve (fun Z h1 h2 h3 => hc Z h1 h2 h3) (H K X f hs hp hg)
