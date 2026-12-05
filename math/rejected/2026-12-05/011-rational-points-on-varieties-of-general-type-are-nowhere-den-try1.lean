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

/-- On a smooth proper variety of general type over a number field, the rational points are
nowhere dense, and stay non-dense after adding any non-dense set of points. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      interior (closure (rationalPoints f)) = ∅ ∧
        ∀ S : Set X, ¬ Dense S → ¬ Dense (rationalPoints f ∪ S)

-- @@ Proof
open AlgebraicGeometry CategoryTheory

lemma univ_irreducible_aux {α : Type*} [TopologicalSpace α] [IrreducibleSpace α] :
    IsIrreducible (Set.univ : Set α) :=
  IrreducibleSpace.isIrreducible_univ α

lemma compl_closure_nonempty_aux {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : ¬ Dense s) : (closure s)ᶜ.Nonempty := by
  rw [Set.nonempty_compl]
  intro e
  exact hs (dense_iff_closure_eq.mpr e)

lemma interior_closure_empty_of_not_dense {α : Type*} [TopologicalSpace α] [IrreducibleSpace α]
    {s : Set α} (hs : ¬ Dense s) : interior (closure s) = ∅ := by
  have hirr : IsIrreducible (Set.univ : Set α) := univ_irreducible_aux
  have hs' : (closure s)ᶜ.Nonempty := compl_closure_nonempty_aux hs
  by_contra hne
  have hW : (interior (closure s)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have key := hirr.isPreirreducible (interior (closure s)) (closure s)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl
    (by rw [Set.univ_inter]; exact hW) (by rw [Set.univ_inter]; exact hs')
  obtain ⟨x, _, hx1, hx2⟩ := key
  exact hx2 (interior_subset hx1)

lemma not_dense_union_aux {α : Type*} [TopologicalSpace α] [IrreducibleSpace α]
    {s t : Set α} (hs : ¬ Dense s) (ht : ¬ Dense t) : ¬ Dense (s ∪ t) := by
  intro h
  have hirr : IsIrreducible (Set.univ : Set α) := univ_irreducible_aux
  have hs' : (closure s)ᶜ.Nonempty := compl_closure_nonempty_aux hs
  have ht' : (closure t)ᶜ.Nonempty := compl_closure_nonempty_aux ht
  have key := hirr.isPreirreducible (closure s)ᶜ (closure t)ᶜ isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl
    (by rw [Set.univ_inter]; exact hs') (by rw [Set.univ_inter]; exact ht')
  obtain ⟨x, _, hx1, hx2⟩ := key
  have hx : x ∈ closure (s ∪ t) := by
    rw [h.closure_eq]
    exact Set.mem_univ x
  rw [closure_union] at hx
  rcases hx with h1 | h1
  · exact hx1 h1
  · exact hx2 h1

theorem main : Hypothesis → Result := by
  intro hyp K _ _ X _ f hs hp hg
  have hnd : ¬ Dense (rationalPoints f) := hyp K X f hs hp hg
  exact ⟨interior_closure_empty_of_not_dense hnd, fun S hS => not_dense_union_aux hnd hS⟩
