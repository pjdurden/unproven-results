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

/-- The structure morphism of the affine line `Spec K[t] → Spec K`. -/
def lineStructure (K : Type) [Field K] :
    Spec (CommRingCat.of (Polynomial K)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))

/-- On a positive dimensional smooth proper variety of general type over a number field there is
a single proper Zariski-closed subset containing the image of every `K`-morphism from the
affine line. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        ∀ g : Spec (CommRingCat.of (Polynomial K)) ⟶ X, g ≫ f = lineStructure K →
          ∀ t : Spec (CommRingCat.of (Polynomial K)), g t ∈ Z

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem exists_eval_ne_zero_of_infinite {K : Type} [Field K] [Infinite K] (p : Polynomial K)
    (hp : p ≠ 0) : ∃ a : K, Polynomial.eval a p ≠ 0 := by
  by_contra h
  push_neg at h
  apply hp
  exact Polynomial.funext (fun r => by simp [h r])

theorem bot_isPrime_field (K : Type) [Field K] : (⊥ : Ideal K).IsPrime := by
  first
  | exact Ideal.isPrime_bot
  | infer_instance
  | exact Ideal.bot_prime

/-- The unique point of `Spec K`. -/
def basePt (K : Type) [Field K] : Spec (CommRingCat.of K) :=
  (⟨⊥, bot_isPrime_field K⟩ : PrimeSpectrum K)

/-- The rational point `t = a` of the affine line. -/
def evalPt (K : Type) [Field K] (a : K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

theorem evalPt_comp (K : Type) [Field K] (a : K) : evalPt K a ≫ lineStructure K = 𝟙 _ := by
  have h1 : CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) ≫
      CommRingCat.ofHom (Polynomial.evalRingHom a) = 𝟙 (CommRingCat.of K) := by
    ext x; simp
  unfold evalPt lineStructure
  rw [← Spec.map_comp, h1, Spec.map_id]

theorem evalPt_mem (K : Type) [Field K] (a : K) :
    evalPt K a (basePt K) ∈ rationalPoints (lineStructure K) :=
  ⟨evalPt K a, evalPt_comp K a, basePt K, rfl⟩

theorem line_rationalPoints_dense (K : Type) [Field K] [Infinite K] :
    Dense (rationalPoints (lineStructure K)) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨v, ⟨q, rfl⟩, hxv, hvU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Polynomial K)).exists_subset_of_mem_open
      hx hU
  have hxq : q ∉ PrimeSpectrum.asIdeal (R := Polynomial K) x := hxv
  have hq0 : q ≠ 0 := by
    intro h0
    apply hxq
    rw [h0]
    exact Ideal.zero_mem _
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_infinite q hq0
  have hmem : evalPt K a (basePt K) ∈
      (PrimeSpectrum.basicOpen q : Set (PrimeSpectrum (Polynomial K))) := by
    change q ∉ Ideal.comap (Polynomial.evalRingHom a) (⊥ : Ideal K)
    rw [Ideal.mem_comap, Ideal.mem_bot]
    first
    | exact ha
    | simpa using ha
  exact ⟨evalPt K a (basePt K), hvU hmem, evalPt_mem K a⟩

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro H K _ _ X _ f hs hp hg
  refine ⟨closure (rationalPoints f), isClosed_closure, ?_, ?_⟩
  · intro hZ
    exact H K X f hs hp hg (dense_iff_closure_eq.mpr hZ)
  · intro g hgf t
    have : Infinite K := by infer_instance
    have hd := line_rationalPoints_dense K
    have hcont : Continuous (fun y : Spec (CommRingCat.of (Polynomial K)) => g y) :=
      g.continuous
    have himg : (fun y : Spec (CommRingCat.of (Polynomial K)) => g y) ''
        rationalPoints (lineStructure K) ⊆ rationalPoints f := by
      rintro _ ⟨y, ⟨s, hs1, p, rfl⟩, rfl⟩
      refine ⟨s ≫ g, ?_, p, ?_⟩
      · rw [Category.assoc, hgf, hs1]
      · rfl
    have h1 : (fun y : Spec (CommRingCat.of (Polynomial K)) => g y) t ∈
        closure ((fun y : Spec (CommRingCat.of (Polynomial K)) => g y) ''
          rationalPoints (lineStructure K)) :=
      image_closure_subset_closure_image hcont ⟨t, hd t, rfl⟩
    exact closure_mono himg h1
