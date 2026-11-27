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

/-- If every irreducible closed subset with more than one point and not inside `E` rationally
dominates a variety of general type, then there are finitely many rational points outside `E`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ Spec (CommRingCat.of K)) (E : Set X),
    (∀ T : Set X, IsClosed T → IsIrreducible T → T.Nontrivial → ¬ T ⊆ E →
      DominatesGeneralType f T) →
    (rationalPoints f \ E).Finite

-- @@ Proof
open AlgebraicGeometry CategoryTheory

lemma compPt {A B C : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (x : A) :
    (a ≫ b) x = b (a x) := by
  rfl

lemma subsingletonSpec (K : Type) [Field K] : Subsingleton (Spec (CommRingCat.of K)) := by
  exact (inferInstance : Subsingleton (PrimeSpectrum K))

lemma reducedSpec (K : Type) [Field K] :
    AlgebraicGeometry.IsReduced (Spec (CommRingCat.of K)) := by
  infer_instance

lemma liftClosed {K : Type} [Field K] {Z X : Scheme.{0}} (i : Z ⟶ X)
    (hi : AlgebraicGeometry.IsClosedImmersion i) (s : Spec (CommRingCat.of K) ⟶ X)
    (p : Spec (CommRingCat.of K)) (z : Z) (h : i z = s p) :
    ∃ t : Spec (CommRingCat.of K) ⟶ Z, t ≫ i = s := by
  have := hi
  have := subsingletonSpec K
  have := reducedSpec K
  have h1 : AlgebraicGeometry.IsClosedImmersion (Limits.pullback.snd i s) := by
    infer_instance
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback z p h
  have h2 : AlgebraicGeometry.Surjective (Limits.pullback.snd i s) :=
    ⟨fun y => ⟨w, hw2.trans (Subsingleton.elim _ _)⟩⟩
  have h3 : IsIso (Limits.pullback.snd i s) :=
    isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (Limits.pullback.snd i s) ≫ Limits.pullback.fst i s, ?_⟩
  rw [Category.assoc, Limits.pullback.condition, IsIso.inv_hom_id_assoc]

lemma liftOpen {K : Type} [Field K] {U Z : Scheme.{0}} (j : U ⟶ Z)
    (hj : AlgebraicGeometry.IsOpenImmersion j) (t : Spec (CommRingCat.of K) ⟶ Z)
    (p : Spec (CommRingCat.of K)) (u : U) (h : j u = t p) :
    ∃ t' : Spec (CommRingCat.of K) ⟶ U, t' ≫ j = t := by
  have := hj
  have := subsingletonSpec K
  have H : Set.range t ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    have hy : p = y := Subsingleton.elim _ _
    subst hy
    exact ⟨u, h⟩
  exact ⟨IsOpenImmersion.lift j t H, IsOpenImmersion.lift_fac j t H⟩

lemma noDense (hyp : Hypothesis) {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (T : Set X) (hdom : DominatesGeneralType f T)
    (hT : T ⊆ closure (rationalPoints f ∩ T)) : False := by
  obtain ⟨Z, U, W, i, j, g, q, hW, hi, hr, hj, hg, hcomp, hsm, hpr, hgt⟩ := hdom
  have hj' : Topology.IsOpenEmbedding (fun u : U => j u) := by
    exact j.isOpenEmbedding
  have hi' : Topology.IsClosedEmbedding (fun z : Z => i z) := by
    exact i.isClosedEmbedding
  have hgc : Continuous (fun u : U => g u) := by
    exact g.continuous
  have hind : Topology.IsInducing (fun z : Z => i z) := hi'.isInducing
  have hinj : ∀ a b : Z, i a = i b → a = b := fun a b hab => hi'.injective hab
  have hjinj : ∀ a b : U, j a = j b → a = b := fun a b hab => hj'.injective hab
  refine hyp K W q hsm hpr hgt ?_
  refine dense_iff_inter_open.2 ?_
  intro O hO hOne
  obtain ⟨u0, hu0⟩ := hg.exists_mem_open hO hOne
  have hopen : IsOpen ((fun u : U => j u) '' ((fun u : U => g u) ⁻¹' O)) :=
    hj'.isOpenMap _ (hO.preimage hgc)
  obtain ⟨V, hV, hVeq⟩ := hind.isOpen_iff.1 hopen
  have hVm : ∀ z : Z, i z ∈ V ↔ ∃ u : U, g u ∈ O ∧ j u = z := by
    intro z
    have hz := Set.ext_iff.1 hVeq z
    exact hz
  have hmem : i (j u0) ∈ V := (hVm (j u0)).2 ⟨u0, hu0, rfl⟩
  have hTmem : i (j u0) ∈ T := by
    rw [← hr]
    exact ⟨j u0, rfl⟩
  obtain ⟨x, hxV, hxr, hxT⟩ := mem_closure_iff.1 (hT hTmem) V hV hmem
  rw [← hr] at hxT
  obtain ⟨z, hz⟩ := hxT
  have hzV : i z ∈ V := by
    rw [hz]
    exact hxV
  obtain ⟨u, huO, huz⟩ := (hVm z).1 hzV
  obtain ⟨s, hs, p, hp⟩ := hxr
  obtain ⟨t, ht⟩ := liftClosed i hi s p z (hz.trans hp.symm)
  have htp : t p = z := by
    apply hinj
    have e : (t ≫ i) p = s p := by rw [ht]
    exact ((compPt t i p).symm.trans e).trans (hp.trans hz.symm)
  obtain ⟨t', ht'⟩ := liftOpen j hj t p u (huz.trans htp.symm)
  have htu : t' p = u := by
    apply hjinj
    have e : (t' ≫ j) p = t p := by rw [ht']
    exact ((compPt t' j p).symm.trans e).trans (htp.trans huz.symm)
  have hsec : (t' ≫ g) ≫ q = 𝟙 _ := by
    rw [Category.assoc, hcomp, ← Category.assoc, ht', ← Category.assoc, ht, hs]
  have hpt : (t' ≫ g) p = g u := (compPt t' g p).trans (congrArg (fun y => g y) htu)
  have hmemW : g u ∈ rationalPoints q := ⟨t' ≫ g, hsec, p, hpt⟩
  exact ⟨g u, huO, hmemW⟩

lemma noethWf (α : Type) [TopologicalSpace α] [hN : TopologicalSpace.NoetherianSpace α] :
    WellFounded (fun A B : TopologicalSpace.Closeds α => A < B) := by
  have h : WellFoundedLT (TopologicalSpace.Closeds α) := by
    first
      | infer_instance
      | exact Iff.mp ((TopologicalSpace.noetherianSpace_TFAE α).out 0 1) hN
  first
    | exact h
    | exact wellFounded_lt
    | exact IsWellFounded.wf

lemma noethStep {α : Type} [TopologicalSpace α] (S : Set α)
    (h : ∀ T : Set α, IsClosed T → IsIrreducible T → T.Nontrivial →
      T ⊆ closure (S ∩ T) → (S ∩ T).Nonempty → False)
    (C : Set α) (hCc : IsClosed C)
    (small : ∀ D : Set α, IsClosed D → D ⊆ C → ∀ x ∈ C, x ∉ D → (S ∩ D).Finite) :
    (S ∩ C).Finite := by
  by_contra hinf
  have hne : (S ∩ C).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    apply hinf
    rw [h0]
    exact Set.finite_empty
  have hcl : closure (S ∩ C) ⊆ C := closure_minimal Set.inter_subset_right hCc
  have hdense : C ⊆ closure (S ∩ C) := by
    intro x hx
    by_contra hxn
    have h1 : (S ∩ closure (S ∩ C)).Finite := small _ isClosed_closure hcl x hx hxn
    have h2 : S ∩ C ⊆ S ∩ closure (S ∩ C) := by
      intro y hy
      exact Set.mem_inter hy.1 (subset_closure hy)
    exact hinf (h1.subset h2)
  have hpre : IsPreirreducible C := by
    intro u v hu hv hxu' hyv'
    obtain ⟨x, hxC, hxu⟩ := hxu'
    obtain ⟨y, hyC, hyv⟩ := hyv'
    by_contra hemp
    have h1 : (S ∩ (C ∩ uᶜ)).Finite :=
      small (C ∩ uᶜ) (hCc.inter hu.isClosed_compl)
        Set.inter_subset_left x hxC (fun hx => (Set.mem_compl_iff u x).1 hx.2 hxu)
    have h2 : (S ∩ (C ∩ vᶜ)).Finite :=
      small (C ∩ vᶜ) (hCc.inter hv.isClosed_compl)
        Set.inter_subset_left y hyC (fun hy => (Set.mem_compl_iff v y).1 hy.2 hyv)
    have h3 : S ∩ C ⊆ (S ∩ (C ∩ uᶜ)) ∪ (S ∩ (C ∩ vᶜ)) := by
      intro z hz
      by_cases hzu : z ∈ u
      · have hzv : z ∈ vᶜ := by
          rw [Set.mem_compl_iff]
          intro hzv
          exact hemp ⟨z, hz.2, hzu, hzv⟩
        exact Set.mem_union_right _ (Set.mem_inter hz.1 (Set.mem_inter hz.2 hzv))
      · have hzu' : z ∈ uᶜ := by
          rw [Set.mem_compl_iff]
          exact hzu
        exact Set.mem_union_left _ (Set.mem_inter hz.1 (Set.mem_inter hz.2 hzu'))
    exact hinf ((h1.union h2).subset h3)
  have hCne : C.Nonempty := hne.mono Set.inter_subset_right
  have hirr : IsIrreducible C := ⟨hCne, hpre⟩
  have hnt : (S ∩ C).Nontrivial := by
    by_contra hn
    have hsub : (S ∩ C).Subsingleton := Set.not_nontrivial_iff.1 hn
    exact hinf hsub.finite
  exact h C hCc hirr (hnt.mono Set.inter_subset_right) hdense hne

lemma noethFinite {α : Type} [TopologicalSpace α] [TopologicalSpace.NoetherianSpace α]
    (S : Set α)
    (h : ∀ T : Set α, IsClosed T → IsIrreducible T → T.Nontrivial →
      T ⊆ closure (S ∩ T) → (S ∩ T).Nonempty → False) : S.Finite := by
  have wf := noethWf α
  have step : ∀ C : TopologicalSpace.Closeds α,
      (∀ D : TopologicalSpace.Closeds α, D < C → (S ∩ (D : Set α)).Finite) →
        (S ∩ (C : Set α)).Finite := by
    intro C ih
    refine noethStep S h (C : Set α) C.isClosed ?_
    intro D hD hDC x hxC hxD
    have hle : (⟨D, hD⟩ : TopologicalSpace.Closeds α) ≤ C := by
      exact hDC
    have hneq : (⟨D, hD⟩ : TopologicalSpace.Closeds α) ≠ C := by
      intro hEq
      have hset : D = (C : Set α) :=
        congrArg (fun A : TopologicalSpace.Closeds α => (A : Set α)) hEq
      apply hxD
      rw [hset]
      exact hxC
    exact ih ⟨D, hD⟩ (lt_of_le_of_ne hle hneq)
  have key : ∀ C : TopologicalSpace.Closeds α, (S ∩ (C : Set α)).Finite := by
    intro C
    exact wf.induction C step
  have hfin : (S ∩ closure S).Finite := key ⟨closure S, isClosed_closure⟩
  have hsub : S ⊆ S ∩ closure S := by
    intro x hx
    exact Set.mem_inter hx (subset_closure hx)
  exact hfin.subset hsub

theorem main : Hypothesis → Result := by
  intro hyp K _ _ X _ f E hT
  refine noethFinite (rationalPoints f \ E) ?_
  intro T hTc hTi hTn hTd hTne
  have hE : ¬ T ⊆ E := by
    intro hsub
    obtain ⟨x, hxS, hxT⟩ := hTne
    exact hxS.2 (hsub hxT)
  have hmono : (rationalPoints f \ E) ∩ T ⊆ rationalPoints f ∩ T := by
    intro x hx
    exact Set.mem_inter hx.1.1 hx.2
  exact noDense hyp f T (hT T hTc hTi hTn hE) (hTd.trans (closure_mono hmono))
