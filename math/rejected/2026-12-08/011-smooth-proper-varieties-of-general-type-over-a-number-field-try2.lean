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

/-- The principal open `D(q) = Spec K[x_1, ..., x_n][1/q]` of affine `n`-space over `K`,
with its structure morphism to `Spec K`. -/
def principalOpenStructure (K : Type) [Field K] {n : ℕ} (q : MvPolynomial (Fin n) K) :
    Spec (CommRingCat.of (Localization.Away q)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom
    ((algebraMap (MvPolynomial (Fin n) K) (Localization.Away q)).comp MvPolynomial.C))

/-- A smooth proper variety of general type over a number field is not unirational:
no `K`-morphism from a nonempty principal open of affine `n`-space has dense image. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (n : ℕ) (q : MvPolynomial (Fin n) K), q ≠ 0 →
    ∀ g : Spec (CommRingCat.of (Localization.Away q)) ⟶ X,
      g ≫ f = principalOpenStructure K q →
      ¬ Dense (Set.range (fun y => g y))

-- @@ Proof
open AlgebraicGeometry CategoryTheory

/-- Evaluation at a point `v` with `q v ≠ 0`, extended to `K[x][1/q]`. -/
def evalAway (K : Type) [Field K] {n : ℕ} (q : MvPolynomial (Fin n) K) (v : Fin n → K)
    (hv : MvPolynomial.eval v q ≠ 0) : Localization.Away q →+* K :=
  (IsLocalization.Away.lift q (isUnit_iff_ne_zero.mpr hv) : Localization.Away q →+* K)

theorem evalAway_algebraMap (K : Type) [Field K] {n : ℕ} (q : MvPolynomial (Fin n) K)
    (v : Fin n → K) (hv : MvPolynomial.eval v q ≠ 0) (p : MvPolynomial (Fin n) K) :
    evalAway K q v hv (algebraMap (MvPolynomial (Fin n) K) (Localization.Away q) p) =
      MvPolynomial.eval v p := by
  unfold evalAway
  first
  | exact IsLocalization.Away.AwayMap.lift_eq q (isUnit_iff_ne_zero.mpr hv) p
  | simp [IsLocalization.Away.lift]

/-- The unique point of `Spec K`. -/
def botPt (K : Type) [Field K] : PrimeSpectrum K :=
  ⟨⊥, by
    first
    | exact Ideal.isPrime_bot
    | exact Ideal.bot_prime
    | infer_instance
    | exact Ideal.bot_isMaximal.isPrime⟩

theorem eq_zero_of_evalAway (K : Type) [Field K] [Infinite K] {n : ℕ}
    (q : MvPolynomial (Fin n) K) (hq : q ≠ 0) (a : Localization.Away q)
    (h : ∀ (v : Fin n → K) (hv : MvPolynomial.eval v q ≠ 0), evalAway K q v hv a = 0) :
    a = 0 := by
  obtain ⟨⟨p, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers q) a
  have h' : ∀ (v : Fin n → K) (hv : MvPolynomial.eval v q ≠ 0),
      evalAway K q v hv (IsLocalization.mk' (Localization.Away q) p y) = 0 := h
  show IsLocalization.mk' (Localization.Away q) p y = 0
  have hpq : p * q = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, map_zero]
    by_cases hv : MvPolynomial.eval v q = 0
    · rw [hv, mul_zero]
    · have h1 := h' v hv
      have h2 := congrArg (evalAway K q v hv)
        (IsLocalization.mk'_spec (Localization.Away q) p y)
      rw [map_mul, h1, zero_mul, evalAway_algebraMap] at h2
      rw [← h2, zero_mul]
  have hp : p = 0 := (mul_eq_zero.mp hpq).resolve_right hq
  rw [hp]
  first
  | exact IsLocalization.mk'_zero _
  | simp

theorem kpoint_mem (K : Type) [Field K] {n : ℕ} (q : MvPolynomial (Fin n) K) (v : Fin n → K)
    (hv : MvPolynomial.eval v q ≠ 0) :
    PrimeSpectrum.comap (evalAway K q v hv) (botPt K) ∈
      rationalPoints (principalOpenStructure K q) := by
  have hrh : (evalAway K q v hv).comp
      ((algebraMap (MvPolynomial (Fin n) K) (Localization.Away q)).comp MvPolynomial.C) =
        RingHom.id K := by
    ext c
    first
    | simp only [RingHom.comp_apply, RingHom.id_apply, evalAway_algebraMap,
        MvPolynomial.eval_C]
    | simp [evalAway_algebraMap]
  have hc : CommRingCat.ofHom ((algebraMap (MvPolynomial (Fin n) K) (Localization.Away q)).comp
      MvPolynomial.C) ≫ CommRingCat.ofHom (evalAway K q v hv) = 𝟙 (CommRingCat.of K) := by
    first
    | (rw [← CommRingCat.ofHom_comp, hrh]; rfl)
    | (ext c; exact RingHom.congr_fun hrh c)
    | (ext c; simp [evalAway_algebraMap])
  simp only [rationalPoints, Set.mem_setOf_eq]
  refine ⟨Spec.map (CommRingCat.ofHom (evalAway K q v hv)), ?_, botPt K, ?_⟩
  · unfold principalOpenStructure
    rw [← Spec.map_comp, hc, Spec.map_id]
  · first
    | rfl
    | simp [Spec.map_base]

theorem dense_of_vanish {R : Type} [CommRing R] (T : Set (PrimeSpectrum R))
    (h : ∀ a : R, (∀ p ∈ T, a ∈ p.asIdeal) → a = 0) : Dense T := by
  rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  have hv : PrimeSpectrum.vanishingIdeal T = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    exact h a ((PrimeSpectrum.mem_vanishingIdeal T a).mp ha)
  rw [hv]
  first
  | exact PrimeSpectrum.zeroLocus_bot
  | simp
  | (ext x; simp)

theorem dense_rationalPoints_principalOpen (K : Type) [Field K] [Infinite K] {n : ℕ}
    (q : MvPolynomial (Fin n) K) (hq : q ≠ 0) :
    Dense (rationalPoints (principalOpenStructure K q)) := by
  have hD : Dense (X := PrimeSpectrum (Localization.Away q))
      (rationalPoints (principalOpenStructure K q)) := by
    apply dense_of_vanish
    intro a ha
    refine eq_zero_of_evalAway K q hq a (fun v hv => ?_)
    have hmem := ha _ (kpoint_mem K q v hv)
    first
    | (have h3 : evalAway K q v hv a ∈ (⊥ : Ideal K) := hmem
       exact Ideal.mem_bot.mp h3)
    | (have h2 : a ∈ (PrimeSpectrum.comap (evalAway K q v hv) (botPt K)).asIdeal := hmem
       rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at h2
       exact Ideal.mem_bot.mp h2)
    | simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, botPt] using hmem
  exact hD

theorem main : Hypothesis → Result := by
  intro H K _ _ X _ f hs hp hg n q hq g hgf hdense
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply H K X f hs hp hg
  have hY := dense_rationalPoints_principalOpen K q hq
  have hgc : Continuous (fun y => g y) := by
    first
    | exact g.continuous
    | exact g.base.hom.continuous
    | exact g.base.hom.2
    | fun_prop
  have hsub : (fun y => g y) '' rationalPoints (principalOpenStructure K q) ⊆
      rationalPoints f := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨s, hs', p, rfl⟩ := hy
    simp only [rationalPoints, Set.mem_setOf_eq]
    refine ⟨s ≫ g, ?_, p, ?_⟩
    · rw [Category.assoc, hgf, hs']
    · first
      | rfl
      | exact Scheme.comp_base_apply s g p
      | simp
  apply Dense.mono hsub
  first
  | exact DenseRange.dense_image (f := fun y => g y) hdense hgc hY
  | (rw [dense_iff_closure_eq]
     apply Set.eq_univ_of_univ_subset
     rw [← hdense.closure_eq]
     refine closure_minimal ?_ isClosed_closure
     rintro _ ⟨y, rfl⟩
     apply image_closure_subset_closure_image hgc
     refine ⟨y, ?_, rfl⟩
     rw [hY.closure_eq]
     exact Set.mem_univ y)
