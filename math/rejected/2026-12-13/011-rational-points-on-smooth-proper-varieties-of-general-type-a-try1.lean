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
open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- Rational points on a smooth proper integral variety of general type over a number field
are nowhere dense, and they lie in finitely many proper irreducible closed subsets. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      interior (closure (rationalPoints f)) = ∅ ∧
      ∃ S : Finset (Closeds X),
        (∀ Z ∈ S, IsIrreducible (Z : Set X) ∧ (Z : Set X) ≠ Set.univ) ∧
        rationalPoints f ⊆ ⋃ Z ∈ S, (Z : Set X)

-- @@ Proof
open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem mem_of_mem_finset_sup {α : Type*} [TopologicalSpace α] (S : Finset (Closeds α)) :
    ∀ x : α, x ∈ ((S.sup id : Closeds α) : Set α) → ∃ Z ∈ S, x ∈ (Z : Set α) := by
  classical
  induction S using Finset.induction_on
  next =>
    intro x hx
    simp at hx
  next a S ha ih =>
    intro x hx
    rw [Finset.sup_insert] at hx
    have hx2 : x ∈ ((id a : Closeds α) : Set α) ∪ ((S.sup id : Closeds α) : Set α) := by
      first
      | exact hx
      | (rw [Closeds.coe_sup] at hx; exact hx)
      | simpa using hx
    rcases hx2 with h | h
    · exact ⟨a, Finset.mem_insert_self a S, h⟩
    · obtain ⟨Z, hZ, hxZ⟩ := ih x h
      exact ⟨Z, Finset.mem_insert_of_mem hZ, hxZ⟩

theorem interior_closure_eq_empty_of_not_dense {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] {s : Set X} (h : ¬ Dense s) : interior (closure s) = ∅ := by
  by_contra hne
  apply h
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hd : Dense (interior (closure s)) := by
    first
    | exact IsOpen.dense isOpen_interior ⟨x, hx⟩
    | exact dense_iff_inter_open.mpr fun U hU hUne =>
        nonempty_preirreducible_inter hU isOpen_interior hUne ⟨x, hx⟩
  have hd2 : Dense (closure s) := Dense.mono interior_subset hd
  exact dense_closure.mp hd2

theorem noetherianSpace_of_smooth_proper {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (hs : AlgebraicGeometry.Smooth f)
    (hp : AlgebraicGeometry.IsProper f) : NoetherianSpace X := by
  haveI := hs
  haveI := hp
  haveI : IsNoetherianRing (CommRingCat.of K) := inferInstanceAs (IsNoetherianRing K)
  haveI : LocallyOfFiniteType f := by
    first | infer_instance | exact hp.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of K)) := by
    first
    | infer_instance
    | exact (inferInstance : IsNoetherian (Spec (CommRingCat.of K))).toIsLocallyNoetherian
  haveI : IsLocallyNoetherian X := by
    first
    | exact LocallyOfFiniteType.isLocallyNoetherian f
    | exact LocallyOfFiniteType.isLocallyNoetherian (f := f)
    | infer_instance
  haveI : QuasiCompact f := by infer_instance
  haveI : CompactSpace X := by
    first
    | exact QuasiCompact.compactSpace_of_compactSpace f
    | exact ⟨by simpa using
        QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ isCompact_univ⟩
    | infer_instance
  haveI : IsNoetherian X := by
    first | exact ⟨⟩ | exact {} | infer_instance
  first | infer_instance | exact IsNoetherian.noetherianSpace

theorem main : Hypothesis → Result := by
  intro hyp K _ _ X _ f hs hp hg
  have hnd : ¬ Dense (rationalPoints f) := hyp K X f hs hp hg
  haveI : IrreducibleSpace X := by
    first | infer_instance | exact irreducibleSpace_of_isIntegral
  haveI : NoetherianSpace X := noetherianSpace_of_smooth_proper f hs hp
  refine ⟨interior_closure_eq_empty_of_not_dense hnd, ?_⟩
  obtain ⟨S, hirr, heq⟩ := NoetherianSpace.exists_finset_irreducible
    (⟨closure (rationalPoints f), isClosed_closure⟩ : Closeds X)
  refine ⟨S, fun Z hZ => ⟨hirr ⟨Z, hZ⟩, ?_⟩, ?_⟩
  · intro hZu
    apply hnd
    have hle : Z ≤ S.sup id := Finset.le_sup (f := id) hZ
    rw [← heq] at hle
    have hsub : (Z : Set X) ⊆ closure (rationalPoints f) := by
      first
      | exact hle
      | exact SetLike.coe_subset_coe.mpr hle
      | simpa using hle
    rw [hZu] at hsub
    rw [dense_iff_closure_eq]
    exact Set.eq_univ_of_univ_subset hsub
  · intro x hx
    have hx' : x ∈ ((S.sup id : Closeds X) : Set X) := by
      rw [← heq]
      first
      | exact subset_closure hx
      | simpa using subset_closure hx
    obtain ⟨Z, hZ, hxZ⟩ := mem_of_mem_finset_sup S x hx'
    first
    | exact Set.mem_iUnion₂.mpr ⟨Z, hZ, hxZ⟩
    | (simp only [Set.mem_iUnion]; exact ⟨Z, hZ, hxZ⟩)
