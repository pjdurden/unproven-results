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

/-- The subset `T` of the `K`-scheme `X` is the image of a closed subscheme `Z`, and some open
subscheme `U` of `Z` has a `K`-morphism with dense image to a smooth proper integral
`K`-scheme `W` of general type. -/
def DominatesGeneralType {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (T : Set X) : Prop :=
  ∃ (Z U W : Scheme.{0}) (i : Z ⟶ X) (j : U ⟶ Z) (g : U ⟶ W)
    (q : W ⟶ Spec (CommRingCat.of K)) (_ : AlgebraicGeometry.IsIntegral W),
    AlgebraicGeometry.IsClosedImmersion i ∧ Set.range i = T ∧
    AlgebraicGeometry.IsOpenImmersion j ∧ DenseRange g ∧ g ≫ q = j ≫ i ≫ f ∧
    AlgebraicGeometry.Smooth q ∧ AlgebraicGeometry.IsProper q ∧ IsGeneralType q

/-- The morphism `Spec L ⟶ Spec ℚ` for a number field `L`. -/
def baseMap (L : Type) [Field L] [NumberField L] :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ L))

/-- Suppose that for every number field `L` the base change `X_L` is a Noetherian space in which
every irreducible closed subset with more than one point and not lying over `E` rationally
dominates a variety of general type over `L`. Then for each `N` only finitely many points of `X`
outside `E` are defined over some number field of absolute discriminant at most `N`. -/
def Result : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℚ)) (E : Set X),
    (∀ (L : Type) [Field L] [NumberField L],
      TopologicalSpace.NoetherianSpace ↥(Limits.pullback f (baseMap L)) ∧
      ∀ T : Set ↥(Limits.pullback f (baseMap L)),
        IsClosed T → IsIrreducible T → T.Nontrivial →
        ¬ T ⊆ (fun y => (Limits.pullback.fst f (baseMap L)) y) ⁻¹' E →
        DominatesGeneralType (Limits.pullback.snd f (baseMap L)) T) →
    ∀ N : ℕ, {x : X | x ∉ E ∧ ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField ↥F)
      (s : Spec (CommRingCat.of ↥F) ⟶ X),
        |NumberField.discr ↥F| ≤ (N : ℤ) ∧ x ∈ Set.range s}.Finite

-- @@ Proof
open AlgebraicGeometry CategoryTheory

lemma exists_min {α : Type} [TopologicalSpace α] [TopologicalSpace.NoetherianSpace α]
    (S : Set α) (hS : S.Infinite) :
    ∃ T : Set α, IsClosed T ∧ IsIrreducible T ∧ (S ∩ T).Infinite ∧ T ⊆ closure (S ∩ T) := by
  obtain ⟨T, hT, hmin⟩ :=
    (wellFounded_lt : WellFounded
      ((· < ·) : TopologicalSpace.Closeds α → TopologicalSpace.Closeds α → Prop)).has_min
      {T : TopologicalSpace.Closeds α | (S ∩ (T : Set α)).Infinite}
      ⟨⊤, by simpa using hS⟩
  have hT' : (S ∩ (T : Set α)).Infinite := hT
  have key : ∀ C : Set α, IsClosed C → (S ∩ ((T : Set α) ∩ C)).Infinite → (T : Set α) ⊆ C := by
    intro C hC hi
    by_contra h
    apply hmin (⟨(T : Set α) ∩ C, T.isClosed.inter hC⟩ : TopologicalSpace.Closeds α) hi
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      exact hx.1
    · intro e
      apply h
      intro x hx
      have e' : (T : Set α) ∩ C = (T : Set α) :=
        congrArg (fun Z : TopologicalSpace.Closeds α => (Z : Set α)) e
      exact (e'.symm.subset hx).2
  refine ⟨(T : Set α), T.isClosed, ⟨?_, ?_⟩, hT', ?_⟩
  · obtain ⟨x, hx⟩ := hT'.nonempty
    exact ⟨x, hx.2⟩
  · intro u v hu hv hxu' hyv'
    obtain ⟨x, hxT, hxu⟩ := hxu'
    obtain ⟨y, hyT, hyv⟩ := hyv'
    by_contra hne
    have hsub : S ∩ (T : Set α) ⊆ (S ∩ ((T : Set α) ∩ uᶜ)) ∪ (S ∩ ((T : Set α) ∩ vᶜ)) := by
      rintro z ⟨hzS, hzT⟩
      by_cases hzu : z ∈ u
      · right
        exact ⟨hzS, hzT, fun hzv => hne ⟨z, hzT, hzu, hzv⟩⟩
      · left
        exact ⟨hzS, hzT, hzu⟩
    rcases Set.infinite_union.mp (hT'.mono hsub) with h | h
    · exact key _ hu.isClosed_compl h hxT hxu
    · exact key _ hv.isClosed_compl h hyT hyv
  · have hsub : S ∩ (T : Set α) ⊆ S ∩ ((T : Set α) ∩ closure (S ∩ (T : Set α))) := by
      intro z hz
      have hz' : z ∈ closure (S ∩ (T : Set α)) := subset_closure hz
      exact ⟨hz.1, hz.2, hz'⟩
    exact key (closure (S ∩ (T : Set α))) isClosed_closure (hT'.mono hsub)

lemma comp_app {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := by
  rfl

lemma spec_subsingleton (K : Type) [Field K] : Subsingleton (Spec (CommRingCat.of K)) := by
  exact inferInstanceAs (Subsingleton (PrimeSpectrum K))

lemma lift_closed {K : Type} [Field K] {Z X : Scheme.{0}} (i : Z ⟶ X)
    (hi : AlgebraicGeometry.IsClosedImmersion i)
    (s : Spec (CommRingCat.of K) ⟶ X) (p : Spec (CommRingCat.of K)) (z : Z) (hz : i z = s p) :
    ∃ t : Spec (CommRingCat.of K) ⟶ Z, t ≫ i = s := by
  have := spec_subsingleton K
  have hred : _root_.IsReduced (CommRingCat.of K) := inferInstanceAs (_root_.IsReduced K)
  have hsurj : AlgebraicGeometry.Surjective (Limits.pullback.snd i s) := ⟨fun y => by
    obtain ⟨w, _, hw⟩ := Scheme.Pullback.exists_preimage_pullback z p hz
    exact ⟨w, hw.trans (Subsingleton.elim _ _)⟩⟩
  have hcl : AlgebraicGeometry.IsClosedImmersion (Limits.pullback.snd i s) := by
    infer_instance
  have hiso : IsIso (Limits.pullback.snd i s) := by
    exact isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (Limits.pullback.snd i s) ≫ Limits.pullback.fst i s, ?_⟩
  rw [Category.assoc, Limits.pullback.condition, IsIso.inv_hom_id_assoc]

lemma lift_open {K : Type} [Field K] {U Z : Scheme.{0}} (j : U ⟶ Z)
    (hj : AlgebraicGeometry.IsOpenImmersion j)
    (s : Spec (CommRingCat.of K) ⟶ Z) (p : Spec (CommRingCat.of K)) (u : U) (hu : j u = s p) :
    ∃ t : Spec (CommRingCat.of K) ⟶ U, t ≫ j = s := by
  have := spec_subsingleton K
  have h : Set.range (fun y => s y) ⊆ Set.range (fun y => j y) := by
    rintro _ ⟨p', rfl⟩
    exact ⟨u, hu.trans (congrArg (fun y => s y) (Subsingleton.elim p p'))⟩
  exact ⟨IsOpenImmersion.lift j s h, IsOpenImmersion.lift_fac _ _ _⟩

lemma closed_inducing {Z X : Scheme.{0}} (i : Z ⟶ X)
    (hi : AlgebraicGeometry.IsClosedImmersion i) :
    Topology.IsInducing (fun z : Z => i z) := by
  exact i.isClosedEmbedding.isInducing

lemma open_embedding {U Z : Scheme.{0}} (j : U ⟶ Z)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    Topology.IsOpenEmbedding (fun u : U => j u) := by
  first
    | exact j.isOpenEmbedding
    | exact hj.base_open
    | exact IsOpenImmersion.isOpenEmbedding j

lemma hom_cont {U W : Scheme.{0}} (g : U ⟶ W) : Continuous (fun u : U => g u) := by
  first
    | exact g.continuous
    | exact g.base.hom.continuous
    | fun_prop

theorem finite_of_dom (hyp : Hypothesis) (K : Type) [Field K] [NumberField K]
    (X : Scheme.{0}) [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ Spec (CommRingCat.of K)) (E : Set X)
    (h : ∀ T : Set X, IsClosed T → IsIrreducible T → T.Nontrivial → ¬ T ⊆ E →
      DominatesGeneralType f T) :
    (rationalPoints f \ E).Finite := by
  by_contra hS
  obtain ⟨T, hTc, hTi, hTinf, hTd⟩ := exists_min (rationalPoints f \ E) hS
  obtain ⟨a0, ha0⟩ := hTinf.nonempty
  have hTnt : T.Nontrivial := by
    obtain ⟨b, hb, c, hc, hbc⟩ := hTinf.nontrivial
    exact ⟨b, hb.2, c, hc.2, hbc⟩
  obtain ⟨Z, U, W, i, j, g, q, hW, hi, hr, hj, hg, hcomm, hsm, hpr, hgt⟩ :=
    h T hTc hTi hTnt (fun hTE => ha0.1.2 (hTE ha0.2))
  refine hyp K W q hsm hpr hgt ?_
  have hind := closed_inducing i hi
  have hje := open_embedding j hj
  have hB : Dense {u : U | g u ∈ rationalPoints q} := by
    rw [dense_iff_inter_open]
    rintro O hO ⟨u0, hu0⟩
    have hjo : IsOpen ((fun u : U => j u) '' O) := hje.isOpenMap O hO
    obtain ⟨O', hO', hOO⟩ := hind.isOpen_iff.mp hjo
    have hmem : i (j u0) ∈ O' := (Set.ext_iff.mp hOO (j u0)).mpr ⟨u0, hu0, rfl⟩
    have hT0 : i (j u0) ∈ T := (Set.ext_iff.mp hr (i (j u0))).mp ⟨j u0, rfl⟩
    have hcl : i (j u0) ∈ closure ((rationalPoints f \ E) ∩ T) := hTd hT0
    obtain ⟨a, haO, ⟨⟨s, hs, p, hp⟩, _⟩, haT⟩ := mem_closure_iff.mp hcl O' hO' hmem
    obtain ⟨z0, hz0⟩ := (Set.ext_iff.mp hr a).mpr haT
    obtain ⟨t, ht⟩ := lift_closed i hi s p z0 (hz0.trans hp.symm)
    have hit : i (t p) = a :=
      (comp_app t i p).symm.trans
        ((congrArg (fun r : Spec (CommRingCat.of K) ⟶ X => r p) ht).trans hp)
    have hzO' : i (t p) ∈ O' := by
      rw [hit]
      exact haO
    have hzO : t p ∈ (fun u : U => j u) '' O := (Set.ext_iff.mp hOO (t p)).mp hzO'
    obtain ⟨u, huO, huz⟩ := hzO
    obtain ⟨v, hv⟩ := lift_open j hj t p u huz
    have hvz : j (v p) = t p :=
      (comp_app v j p).symm.trans
        (congrArg (fun r : Spec (CommRingCat.of K) ⟶ Z => r p) hv)
    have hvu : v p = u := hje.injective (hvz.trans huz.symm)
    have hgu : g u ∈ rationalPoints q := by
      refine ⟨v ≫ g, ?_, p, ?_⟩
      · calc (v ≫ g) ≫ q = ((v ≫ j) ≫ i) ≫ f := by
              rw [Category.assoc, hcomm]
              simp only [Category.assoc]
          _ = 𝟙 _ := by rw [hv, ht, hs]
      · exact (comp_app v g p).trans (congrArg (fun y => g y) hvu)
    exact ⟨u, huO, hgu⟩
  refine Dense.mono ?_ (hg.dense_image (hom_cont g) hB)
  rintro _ ⟨u, hu, rfl⟩
  exact hu

lemma spec_unique (L : Type) [Field L]
    (a b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of ℚ)) : a = b := by
  have h : Spec.preimage a = Spec.preimage b := by
    apply CommRingCat.hom_ext
    first
      | exact @Subsingleton.elim (ℚ →+* L) inferInstance _ _
      | exact RingHom.ext_rat _ _
  calc a = Spec.map (Spec.preimage a) := (Spec.map_preimage a).symm
    _ = Spec.map (Spec.preimage b) := by rw [h]
    _ = b := Spec.map_preimage b

theorem finite_L (hyp : Hypothesis) (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℚ))
    (E : Set X) (L : Type) [Field L] [NumberField L]
    (hN : TopologicalSpace.NoetherianSpace ↥(Limits.pullback f (baseMap L)))
    (h : ∀ T : Set ↥(Limits.pullback f (baseMap L)),
        IsClosed T → IsIrreducible T → T.Nontrivial →
        ¬ T ⊆ (fun y => (Limits.pullback.fst f (baseMap L)) y) ⁻¹' E →
        DominatesGeneralType (Limits.pullback.snd f (baseMap L)) T) :
    {x : X | x ∉ E ∧ ∃ s : Spec (CommRingCat.of L) ⟶ X, x ∈ Set.range s}.Finite := by
  have hfin := finite_of_dom hyp L (Limits.pullback f (baseMap L))
    (Limits.pullback.snd f (baseMap L))
    ((fun y => (Limits.pullback.fst f (baseMap L)) y) ⁻¹' E) h
  refine (hfin.image (fun y => (Limits.pullback.fst f (baseMap L)) y)).subset ?_
  rintro x ⟨hxE, s, p, hp⟩
  have hsq : s ≫ f = 𝟙 _ ≫ baseMap L := spec_unique L _ _
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Spec (CommRingCat.of L) ⟶ Limits.pullback f (baseMap L),
      r ≫ Limits.pullback.fst f (baseMap L) = s ∧
      r ≫ Limits.pullback.snd f (baseMap L) = 𝟙 _ :=
    ⟨Limits.pullback.lift s (𝟙 _) hsq, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have hrp : (Limits.pullback.fst f (baseMap L)) (r p) = x :=
    (comp_app r (Limits.pullback.fst f (baseMap L)) p).symm.trans
      ((congrArg (fun w : Spec (CommRingCat.of L) ⟶ X => w p) hr1).trans hp)
  refine ⟨r p, ⟨⟨r, hr2, p, rfl⟩, ?_⟩, hrp⟩
  intro hh
  have hh' : (Limits.pullback.fst f (baseMap L)) (r p) ∈ E := hh
  rw [hrp] at hh'
  exact hxE hh'

lemma hermite (N : ℕ) :
    {K : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} |
      haveI : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2
      |NumberField.discr K.1| ≤ (N : ℤ)}.Finite := by
  first
    | exact NumberField.finite_of_discr_bdd ℂ N
    | exact NumberField.finite_of_discr_bdd N ℂ
    | exact NumberField.finite_of_discr_bdd (A := ℂ) N
    | exact NumberField.finite_of_discr_bdd ℂ
    | exact NumberField.finite_of_discr_bdd

theorem main : Hypothesis → Result := by
  intro hyp X f E hcond N
  refine ((hermite N).biUnion
    (t := fun F : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} =>
      {x : X | x ∉ E ∧ ∃ s : Spec (CommRingCat.of ↥F.1) ⟶ X, x ∈ Set.range s})
    ?_).subset ?_
  · intro F _
    have : NumberField F.1 := @NumberField.mk _ _ inferInstance F.2
    exact finite_L hyp X f E ↥F.1 (hcond ↥F.1).1 (hcond ↥F.1).2
  · rintro x ⟨hxE, F, hF, s, hd, hs⟩
    have hfd : FiniteDimensional ℚ ↥F := by
      first
        | exact hF.to_finiteDimensional
        | infer_instance
    exact Set.mem_iUnion₂.mpr ⟨⟨F, hfd⟩, hd, hxE, s, hs⟩
