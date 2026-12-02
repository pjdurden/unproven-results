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

/-- On a smooth proper variety of general type over a number field `K`, the points whose
residue field admits some ring embedding into `K` (no compatibility with the structure map
required) are not Zariski dense. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ¬ Dense {x : X | Nonempty (X.residueField x →+* K)}

-- @@ Proof
open AlgebraicGeometry CategoryTheory

theorem ringEnd_surjective_of_numberField {K : Type} [Field K] [NumberField K]
    (φK : K →+* K) : Function.Surjective φK := by
  let L : K →ₗ[ℚ] K := φK.toRatAlgHom.toLinearMap
  have hL : Function.Injective L := φK.injective
  exact LinearMap.injective_iff_surjective.mp hL

theorem bot_isPrime_of_field (K : Type) [Field K] : (⊥ : Ideal K).IsPrime := by
  first
    | exact Ideal.isPrime_bot
    | exact Ideal.bot_prime
    | exact (Ideal.bot_isMaximal).isPrime
    | exact Ideal.IsMaximal.isPrime Ideal.bot_isMaximal

theorem mem_rationalPoints_of_hom {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (x : X) (φ : X.residueField x →+* K) :
    x ∈ rationalPoints f := by
  let t : Spec (CommRingCat.of K) ⟶ X :=
    Spec.map (CommRingCat.ofHom φ : X.residueField x ⟶ CommRingCat.of K) ≫
      X.fromSpecResidueField x
  let ψ : CommRingCat.of K ⟶ CommRingCat.of K := Spec.preimage (t ≫ f)
  have hψ : Spec.map ψ = t ≫ f := Spec.map_preimage _
  let φK : K →+* K := ψ.hom
  have hinj : Function.Injective φK := φK.injective
  have hsurj : Function.Surjective φK := ringEnd_surjective_of_numberField φK
  let e : K ≃+* K := RingEquiv.ofBijective φK ⟨hinj, hsurj⟩
  let g : CommRingCat.of K ⟶ CommRingCat.of K := CommRingCat.ofHom e.symm.toRingHom
  let s : Spec (CommRingCat.of K) ⟶ X := Spec.map g ≫ t
  have key : ψ ≫ g = 𝟙 _ := by
    apply CommRingCat.hom_ext
    ext a
    first
      | exact e.symm_apply_apply a
      | simp [g, e, φK]
  have hs : s ≫ f = 𝟙 _ := by
    calc s ≫ f = Spec.map g ≫ (t ≫ f) := Category.assoc _ _ _
      _ = Spec.map g ≫ Spec.map ψ := by rw [hψ]
      _ = Spec.map (ψ ≫ g) := by
          first
            | exact (Spec.map_comp _ _).symm
            | simp
      _ = 𝟙 _ := by
          rw [key]
          first
            | exact Spec.map_id _
            | simp
  let p : PrimeSpectrum K := ⟨⊥, bot_isPrime_of_field K⟩
  have hp : s p = x := by
    first
      | exact Scheme.fromSpecResidueField_apply (X := X) x _
      | exact X.fromSpecResidueField_apply x _
      | (show (X.fromSpecResidueField x)
            ((Spec.map (CommRingCat.ofHom φ : X.residueField x ⟶ CommRingCat.of K))
              ((Spec.map g) p)) = x
         first
           | exact Scheme.fromSpecResidueField_apply (X := X) x _
           | exact X.fromSpecResidueField_apply x _)
      | simp [s, t, Scheme.fromSpecResidueField_apply]
  have goal : ∃ s : Spec (CommRingCat.of K) ⟶ X, s ≫ f = 𝟙 _ ∧ ∃ p, s p = x :=
    ⟨s, hs, p, hp⟩
  first
    | exact goal
    | (simp only [rationalPoints, Set.mem_setOf_eq]; exact goal)

theorem main : Hypothesis → Result := by
  intro hyp K _ _ X _ f hsm hpr hgt hdense
  have hsub : {x : X | Nonempty (X.residueField x →+* K)} ⊆ rationalPoints f := by
    intro x hx
    have hx' : Nonempty (X.residueField x →+* K) := hx
    obtain ⟨φ⟩ := hx'
    exact mem_rationalPoints_of_hom f x φ
  exact hyp K X f hsm hpr hgt (hdense.mono hsub)
