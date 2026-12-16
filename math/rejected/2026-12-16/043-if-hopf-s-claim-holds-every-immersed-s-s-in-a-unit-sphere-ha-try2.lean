-- @@ Hyp
open Metric

/-- The model 2-dimensional Euclidean space. -/
abbrev HopfE2 := EuclideanSpace ℝ (Fin 2)

/-- The round unit 2-sphere in `ℝ³`, with Mathlib's smooth manifold structure. -/
abbrev HopfS2 := sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

instance hopfFact3 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The four-manifold `S² × S²`. -/
abbrev HopfM := HopfS2 × HopfS2

/-- The model vector space of `S² × S²` (each tangent space is this space). -/
abbrev HopfV := HopfE2 × HopfE2

/-- The model with corners of `S² × S²` (no boundary: its range is everything). -/
abbrev HopfI : ModelWithCorners ℝ HopfV (ModelProd HopfE2 HopfE2) :=
  (modelWithCornersSelf ℝ HopfE2).prod (modelWithCornersSelf ℝ HopfE2)

/-- A field of bilinear forms `g x` on the tangent spaces `T_x M`, using Mathlib's
identification `T_x M = HopfV` given by the chart at `x`. This is the metric written in
the chart at `p`, at the coordinate point `y`. -/
def hopfCoordMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) (y : HopfV) :
    HopfV →L[ℝ] HopfV →L[ℝ] ℝ :=
  let q := (extChartAt HopfI p).symm y
  let T : HopfV →L[ℝ] HopfV :=
    fderiv ℝ ((extChartAt HopfI q) ∘ (extChartAt HopfI p).symm) y
  (g q).bilinearComp T T

/-- `g` is a smooth (C^∞) Riemannian metric on `S² × S²`: it is symmetric, positive
definite, and smooth in every chart. -/
def HopfIsSmoothMetric (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, u ≠ 0 → 0 < g x u u) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordMetric g p)
    (extChartAt HopfI p).target

/-- `Γ` gives the Christoffel symbols of the Levi-Civita connection of the coordinate
metric `G` on `U` (Koszul formula: `G(Γ(u,w), z) = ½(∂_u G(w,z) + ∂_w G(u,z) − ∂_z G(u,w))`). -/
def HopfIsChristoffel (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (U : Set HopfV) : Prop :=
  ∀ y ∈ U, ∀ u w z : HopfV,
    G y (Γ y u w) z =
      (1 / 2 : ℝ) * (fderiv ℝ G y u w z + fderiv ℝ G y w u z - fderiv ℝ G y z u w)

/-- Riemann curvature in coordinates, `R(u,v)w = ∇_u∇_v w − ∇_v∇_u w` for coordinate
(constant) fields. -/
def hopfCoordCurv (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v w : HopfV) : HopfV :=
  fderiv ℝ Γ y u v w - fderiv ℝ Γ y v u w + Γ y u (Γ y v w) - Γ y v (Γ y u w)

/-- The metric `g` has strictly positive sectional curvature at every point:
`⟨R(u,v)v, u⟩ > 0` for every pair of linearly independent tangent vectors. -/
def HopfPositiveSectional (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      0 < hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- Hopf conjecture: `S² × S²` admits no smooth Riemannian metric of positive
sectional curvature. -/
def Hypothesis : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g ∧ HopfPositiveSectional g

-- @@ Stmt
/-- A map `F` from `S² × S²` to `ℝⁿ`, written in the chart at `p`. -/
def sphCoordMap {n : ℕ} (F : HopfM → EuclideanSpace ℝ (Fin n)) (p : HopfM) (y : HopfV) :
    EuclideanSpace ℝ (Fin n) :=
  F ((extChartAt HopfI p).symm y)

/-- `F` is a smooth immersion: in every chart it is smooth with injective derivative. -/
def SphIsSmoothImmersion {n : ℕ} (F : HopfM → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p : HopfM,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sphCoordMap F p) (extChartAt HopfI p).target ∧
    ∀ y ∈ (extChartAt HopfI p).target,
      Function.Injective (fderiv ℝ (sphCoordMap F p) y)

/-- Every smooth immersion of `S² × S²` into a unit sphere of any dimension has a point `p` and
a direction `u ≠ 0` such that each curve through `p` with velocity `u` (and any coordinate
acceleration `z`) has squared Euclidean curvature at least `3/2`. The image velocity is `dF u`
and the image acceleration is `D²F(u,u) + dF z`. -/
def Result : Prop :=
  ∀ (n : ℕ) (F : HopfM → EuclideanSpace ℝ (Fin n)),
    SphIsSmoothImmersion F → (∀ x, ‖F x‖ = 1) →
    ∃ (p : HopfM) (u : HopfV), u ≠ 0 ∧ ∀ z : HopfV,
      (3 / 2 : ℝ) * ‖fderiv ℝ (sphCoordMap F p) (extChartAt HopfI p p) u‖ ^ 4 ≤
        ‖fderiv ℝ (fderiv ℝ (sphCoordMap F p)) (extChartAt HopfI p p) u u
          + fderiv ℝ (sphCoordMap F p) (extChartAt HopfI p p) z‖ ^ 2

-- @@ Proof
/-- Smoothness exponent used throughout. -/
abbrev sphInf : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

lemma sph_one_le : (1 : WithTop ℕ∞) ≤ sphInf :=
  WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)

lemma sph_two_le : (2 : WithTop ℕ∞) ≤ sphInf :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

lemma sph_inf_le : sphInf + 1 ≤ sphInf :=
  WithTop.coe_le_coe.2 (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)

section Generic

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sph_diffAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {y : V}
    (h : ContDiffAt ℝ sphInf f y) : DifferentiableAt ℝ f y :=
  (h.of_le sph_one_le).differentiableAt
    (by first | exact one_ne_zero | exact le_rfl)

lemma sph_symm2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {y : V}
    (h : ContDiffAt ℝ sphInf f y) (u v : V) :
    fderiv ℝ (fderiv ℝ f) y u v = fderiv ℝ (fderiv ℝ f) y v u := by
  have hs : IsSymmSndFDerivAt ℝ f y := by
    refine h.isSymmSndFDerivAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    exact sph_two_le
  exact hs u v

/-- The real inner product as a bilinear map. -/
def sphInner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y : E => (inner ℝ x y : ℝ))
      (fun a b c => inner_add_left a b c)
      (fun c a b => by simp [real_inner_smul_left])
      (fun a b c => inner_add_right a b c)
      (fun c a b => by simp [real_inner_smul_right]))
    1 (fun x y => by
      rw [one_mul]
      exact norm_inner_le_norm (𝕜 := ℝ) x y)

lemma sphInner_apply (x y : E) : sphInner E x y = (inner ℝ x y : ℝ) := rfl

/-- `sphP L e z = ⟨e, L z⟩`. -/
def sphP (L : V →L[ℝ] E) : E →L[ℝ] (V →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ V E ℝ).flip L).comp (sphInner E)

/-- Pullback of the inner product: `sphPull L u v = ⟨L u, L v⟩`. -/
def sphPull (L : V →L[ℝ] E) : V →L[ℝ] (V →L[ℝ] ℝ) := (sphP L).comp L

lemma sphPull_apply (L : V →L[ℝ] E) (u v : V) :
    sphPull L u v = (inner ℝ (L u) (L v) : ℝ) := rfl

lemma sphPull_symm (L : V →L[ℝ] E) (u v : V) : sphPull L u v = sphPull L v u := by
  rw [sphPull_apply, sphPull_apply]
  exact real_inner_comm _ _

lemma sphPull_pos (L : V →L[ℝ] E) (hL : Function.Injective L) (u : V) (hu : u ≠ 0) :
    0 < sphPull L u u := by
  rw [sphPull_apply, real_inner_self_eq_norm_sq]
  have h1 : 0 < ‖L u‖ := norm_pos_iff.2 (fun h0 => hu (hL (by rw [h0, map_zero])))
  exact pow_pos h1 2

/-- A fixed basis of `V`, as a family of vectors. -/
def sphB (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    Fin (Module.finrank ℝ V) → V :=
  fun i => Module.finBasis ℝ V i

/-- `sphT L e i = ⟨L bᵢ, e⟩`. -/
def sphT [FiniteDimensional ℝ V] (L : V →L[ℝ] E) :
    E →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
  ContinuousLinearMap.pi fun i => sphInner E (L (sphB V i))

/-- The Gram map `sphS L u i = ⟨L bᵢ, L u⟩`. -/
def sphS [FiniteDimensional ℝ V] (L : V →L[ℝ] E) :
    V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
  (sphT L).comp L

lemma sph_span [FiniteDimensional ℝ V] (L : V →L[ℝ] E) (x : E)
    (h : ∀ i, (inner ℝ (L (sphB V i)) x : ℝ) = 0) (z : V) :
    (inner ℝ x (L z) : ℝ) = 0 := by
  have h1 : (((sphInner E x).comp L : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ) = 0 := by
    refine (Module.finBasis ℝ V).ext fun i => ?_
    have h2 : (inner ℝ x (L (sphB V i)) : ℝ) = 0 := (real_inner_comm _ _).trans (h i)
    exact h2
  have h3 := congrArg (fun φ : V →ₗ[ℝ] ℝ => φ z) h1
  exact h3

lemma sphS_inj [FiniteDimensional ℝ V] (L : V →L[ℝ] E) (hL : Function.Injective L) :
    Function.Injective (sphS L) := by
  refine (injective_iff_map_eq_zero (sphS L)).2 ?_
  intro u hu
  have h1 : ∀ i, (inner ℝ (L (sphB V i)) (L u) : ℝ) = 0 := fun i => congrFun hu i
  have h2 : (inner ℝ (L u) (L u) : ℝ) = 0 := sph_span L (L u) h1 u
  have h3 : L u = 0 := inner_self_eq_zero.1 h2
  exact hL (by rw [h3, map_zero])

lemma sph_equiv [FiniteDimensional ℝ V] (L : V →L[ℝ] E) (hL : Function.Injective L) :
    ∃ e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      (e : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ)) = sphS L := by
  have hinj := sphS_inj L hL
  have hdim : Module.finrank ℝ V
      = Module.finrank ℝ (Fin (Module.finrank ℝ V) → ℝ) := by
    first
      | exact (Module.finrank_fin_fun ℝ).symm
      | simp
  refine ⟨(LinearMap.linearEquivOfInjective
    ((sphS L : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ)) :
      V →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)) hinj
    hdim).toContinuousLinearEquiv, ?_⟩
  refine ContinuousLinearMap.ext fun u => ?_
  first
    | rfl
    | simp

lemma sph_inv [FiniteDimensional ℝ V] (L : V →L[ℝ] E) (hL : Function.Injective L)
    (φ : Fin (Module.finrank ℝ V) → ℝ) :
    sphS L (ContinuousLinearMap.inverse (sphS L) φ) = φ := by
  obtain ⟨e, he⟩ := sph_equiv L hL
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply φ

/-- The left inverse of `L` given by orthogonal projection to the range. -/
def sphA [FiniteDimensional ℝ V] (L : V →L[ℝ] E) : E →L[ℝ] V :=
  (ContinuousLinearMap.inverse (sphS L)).comp (sphT L)

lemma sphA_spec [FiniteDimensional ℝ V] (L : V →L[ℝ] E) (hL : Function.Injective L)
    (e : E) (z : V) :
    (inner ℝ (L (sphA L e)) (L z) : ℝ) = inner ℝ e (L z) := by
  have h2 : ∀ i, (inner ℝ (L (sphB V i)) (L (sphA L e)) : ℝ)
      = inner ℝ (L (sphB V i)) e := fun i => congrFun (sph_inv L hL (sphT L e)) i
  have h3 : ∀ i, (inner ℝ (L (sphB V i)) (L (sphA L e) - e) : ℝ) = 0 := by
    intro i
    rw [inner_sub_right, h2 i, sub_self]
  have h4 := sph_span L (L (sphA L e) - e) h3 z
  rw [inner_sub_left] at h4
  linarith

lemma sph_evS {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {H : V → V →L[ℝ] W}
    {U : Set V} (h : ContDiffOn ℝ sphInf H U) (v : V) :
    ContDiffOn ℝ sphInf (fun y => H y v) U :=
  h.clm_apply contDiffOn_const

lemma sph_clm [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : V → V →L[ℝ] W} {U : Set V}
    (h : ∀ v, ContDiffOn ℝ sphInf (fun y => H y v) U) : ContDiffOn ℝ sphInf H U :=
  contDiffOn_clm_apply.2 h

lemma sphPull_smooth [FiniteDimensional ℝ V] {D : V → V →L[ℝ] E} {U : Set V}
    (h : ContDiffOn ℝ sphInf D U) :
    ContDiffOn ℝ sphInf (fun y => sphPull (D y)) U := by
  refine sph_clm (W := V →L[ℝ] ℝ) ?_
  intro u
  refine sph_clm (W := ℝ) ?_
  intro v
  have h1 : ContDiffOn ℝ sphInf (fun y => (inner ℝ (D y u) (D y v) : ℝ)) U :=
    ContDiffOn.inner ℝ (sph_evS h u) (sph_evS h v)
  exact h1

lemma sphT_smooth [FiniteDimensional ℝ V] {D : V → V →L[ℝ] E} {a : V → E} {U : Set V}
    (h : ContDiffOn ℝ sphInf D U) (ha : ContDiffOn ℝ sphInf a U) :
    ContDiffOn ℝ sphInf (fun y => sphT (D y) (a y)) U := by
  refine contDiffOn_pi.2 ?_
  intro i
  have h1 : ContDiffOn ℝ sphInf (fun y => (inner ℝ (D y (sphB V i)) (a y) : ℝ)) U :=
    ContDiffOn.inner ℝ (sph_evS h (sphB V i)) ha
  exact h1

lemma sphS_smooth [FiniteDimensional ℝ V] {D : V → V →L[ℝ] E} {U : Set V}
    (h : ContDiffOn ℝ sphInf D U) :
    ContDiffOn ℝ sphInf (fun y => sphS (D y)) U := by
  refine sph_clm (W := Fin (Module.finrank ℝ V) → ℝ) ?_
  intro u
  have h1 : ContDiffOn ℝ sphInf (fun y => sphT (D y) (D y u)) U :=
    sphT_smooth h (sph_evS h u)
  exact h1

lemma sph_inv_smooth [FiniteDimensional ℝ V] [CompleteSpace V] {D : V → V →L[ℝ] E}
    {U : Set V} (h : ContDiffOn ℝ sphInf D U) (hi : ∀ y ∈ U, Function.Injective (D y)) :
    ContDiffOn ℝ sphInf (fun y => ContinuousLinearMap.inverse (sphS (D y))) U := by
  intro y hy
  obtain ⟨e, he⟩ := sph_equiv (D y) (hi y hy)
  have h2 : ContDiffAt ℝ sphInf
      (ContinuousLinearMap.inverse : (V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ)) →
        ((Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] V))
      (sphS (D y)) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  have h3 := ContDiffAt.comp_contDiffWithinAt (f := fun y => sphS (D y)) y h2
    (sphS_smooth h y hy)
  exact h3

/-- Postcomposition of a bilinear map with a linear map. -/
def sphPost [FiniteDimensional ℝ V] {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : W →L[ℝ] X) (T : V →L[ℝ] V →L[ℝ] W) : V →L[ℝ] V →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun u => A.comp (T u)
       map_add' := fun u v => ContinuousLinearMap.ext fun w => by
         have h1 : T (u + v) w = T u w + T v w :=
           congrArg (fun S : V →L[ℝ] W => S w) (map_add T u v)
         have h2 : A (T (u + v) w) = A (T u w + T v w) := congrArg (fun e => A e) h1
         exact h2.trans (map_add A (T u w) (T v w))
       map_smul' := fun c u => ContinuousLinearMap.ext fun w => by
         have h1 : T (c • u) w = c • T u w :=
           congrArg (fun S : V →L[ℝ] W => S w) (map_smul T c u)
         have h2 : A (T (c • u) w) = A (c • T u w) := congrArg (fun e => A e) h1
         exact h2.trans (map_smul A c (T u w)) } : V →ₗ[ℝ] (V →L[ℝ] X))

lemma sphPost_apply [FiniteDimensional ℝ V] {W X : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : W →L[ℝ] X) (T : V →L[ℝ] V →L[ℝ] W) (u w : V) :
    sphPost A T u w = A (T u w) := by
  first
    | rfl
    | simp [sphPost]

/-- The Christoffel field of the metric induced by `f`: the tangential part of `D²f`. -/
def sphGam [FiniteDimensional ℝ V] (f : V → E) (y : V) : V →L[ℝ] V →L[ℝ] V :=
  sphPost (sphA (fderiv ℝ f y)) (fderiv ℝ (fderiv ℝ f) y)

lemma sphGam_apply [FiniteDimensional ℝ V] (f : V → E) (y u w : V) :
    sphGam f y u w = sphA (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y u w) :=
  sphPost_apply (sphA (fderiv ℝ f y)) (fderiv ℝ (fderiv ℝ f) y) u w

lemma sph_D_smooth {f : V → E} {U : Set V} (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U) :
    ContDiffOn ℝ sphInf (fderiv ℝ f) U :=
  hf.fderiv_of_isOpen hU sph_inf_le

lemma sph_D2_smooth {f : V → E} {U : Set V} (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U) :
    ContDiffOn ℝ sphInf (fderiv ℝ (fderiv ℝ f)) U :=
  (sph_D_smooth hU hf).fderiv_of_isOpen hU sph_inf_le

lemma sph_gam_smooth [FiniteDimensional ℝ V] [CompleteSpace V] {f : V → E} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U)
    (hi : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) :
    ContDiffOn ℝ sphInf (sphGam f) U := by
  refine sph_clm (W := V →L[ℝ] V) ?_
  intro v
  refine sph_clm (W := V) ?_
  intro w
  have h0 : ContDiffOn ℝ sphInf (fun y => fderiv ℝ (fderiv ℝ f) y v) U :=
    sph_evS (W := V →L[ℝ] E) (sph_D2_smooth hU hf) v
  have h1 : ContDiffOn ℝ sphInf (fun y => fderiv ℝ (fderiv ℝ f) y v w) U :=
    sph_evS (W := E) h0 w
  have h2 := sphT_smooth (sph_D_smooth hU hf) h1
  have h3 : ContDiffOn ℝ sphInf
      (fun y => ContinuousLinearMap.inverse (sphS (fderiv ℝ f y))
        (sphT (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y v w))) U :=
    (sph_inv_smooth (sph_D_smooth hU hf) hi).clm_apply h2
  exact h3.congr (fun y _ => sphGam_apply f y v w)

lemma sph_gam_spec [FiniteDimensional ℝ V] {f : V → E} {y : V}
    (hi : Function.Injective (fderiv ℝ f y)) (v w z : V) :
    (inner ℝ (fderiv ℝ f y (sphGam f y v w)) (fderiv ℝ f y z) : ℝ)
      = inner ℝ (fderiv ℝ (fderiv ℝ f) y v w) (fderiv ℝ f y z) := by
  rw [sphGam_apply]
  exact sphA_spec (fderiv ℝ f y) hi _ z

/-- Derivative along a line. -/
lemma sph_line {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {H : V → W} {y : V}
    (h : DifferentiableAt ℝ H y) (u : V) :
    HasDerivAt (fun t : ℝ => H (y + t • u)) (fderiv ℝ H y u) 0 := by
  first
    | exact h.hasFDerivAt.hasLineDerivAt u
    | (have h1 : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
         simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
       have h2 : HasFDerivAt H (fderiv ℝ H y) ((fun t : ℝ => y + t • u) 0) := by
         simpa using h.hasFDerivAt
       exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1)

lemma sph_lineA {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {H : V → V →L[ℝ] W}
    {y : V} (h : DifferentiableAt ℝ H y) (u w : V) :
    HasDerivAt (fun t : ℝ => H (y + t • u) w) (fderiv ℝ H y u w) 0 := by
  have h1 := (sph_line h u).clm_apply (hasDerivAt_const (0 : ℝ) w)
  refine HasDerivAt.congr_deriv h1 ?_
  simp

lemma sph_lineB {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : V → V →L[ℝ] V →L[ℝ] W} {y : V} (h : DifferentiableAt ℝ H y) (u v w : V) :
    HasDerivAt (fun t : ℝ => H (y + t • u) v w) (fderiv ℝ H y u v w) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => H (y + t • u) v) (fderiv ℝ H y u v) 0 :=
    sph_lineA (W := V →L[ℝ] W) h u v
  have h1 := h0.clm_apply (hasDerivAt_const (0 : ℝ) w)
  refine HasDerivAt.congr_deriv h1 ?_
  simp

lemma sph_dinner {a b : ℝ → E} {a' b' : E} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => (inner ℝ (a s) (b s) : ℝ))
      ((inner ℝ a' (b t) : ℝ) + inner ℝ (a t) b') t := by
  first
    | exact HasDerivAt.congr_deriv (HasDerivAt.inner ℝ ha hb) (add_comm _ _)
    | (have h := ((hasDerivAt_const t (sphInner E)).clm_apply ha).clm_apply hb
       refine HasDerivAt.congr_deriv h ?_
       simp [sphInner_apply])

lemma sph_ev {U : Set V} (hU : IsOpen U) {y : V} (hy : y ∈ U) (u : V) :
    ∀ᶠ t in nhds (0 : ℝ), y + t • u ∈ U := by
  have hc : Continuous (fun t : ℝ => y + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => y + t • u) ⁻¹' U := by
    simpa using hy
  exact (hU.preimage hc).mem_nhds h0

lemma sph_dpull {f : V → E} {y : V} (hD : DifferentiableAt ℝ (fderiv ℝ f) y)
    (hG : DifferentiableAt ℝ (fun y => sphPull (fderiv ℝ f y)) y) (u w z : V) :
    fderiv ℝ (fun y => sphPull (fderiv ℝ f y)) y u w z
      = (inner ℝ (fderiv ℝ (fderiv ℝ f) y u w) (fderiv ℝ f y z) : ℝ)
        + inner ℝ (fderiv ℝ f y w) (fderiv ℝ (fderiv ℝ f) y u z) := by
  have h1 : HasDerivAt (fun t : ℝ => (inner ℝ (fderiv ℝ f (y + t • u) w)
      (fderiv ℝ f (y + t • u) z) : ℝ))
      (fderiv ℝ (fun y => sphPull (fderiv ℝ f y)) y u w z) 0 := sph_lineB hG u w z
  have h2 := sph_dinner (sph_lineA hD u w) (sph_lineA hD u z)
  have h := HasDerivAt.unique h1 h2
  simp only [add_zero, zero_smul] at h
  exact h

lemma sph_christ [FiniteDimensional ℝ V] {f : V → E} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U)
    (hi : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) {y : V} (hy : y ∈ U) (u w z : V) :
    sphPull (fderiv ℝ f y) (sphGam f y u w) z =
      (1 / 2 : ℝ) * (fderiv ℝ (fun y => sphPull (fderiv ℝ f y)) y u w z
        + fderiv ℝ (fun y => sphPull (fderiv ℝ f y)) y w u z
        - fderiv ℝ (fun y => sphPull (fderiv ℝ f y)) y z u w) := by
  have hN := hU.mem_nhds hy
  have hfy : ContDiffAt ℝ sphInf f y := hf.contDiffAt hN
  have hD : DifferentiableAt ℝ (fderiv ℝ f) y :=
    sph_diffAt ((sph_D_smooth hU hf).contDiffAt hN)
  have hG : DifferentiableAt ℝ (fun y => sphPull (fderiv ℝ f y)) y :=
    sph_diffAt ((sphPull_smooth (sph_D_smooth hU hf)).contDiffAt hN)
  have e1 := sph_dpull hD hG u w z
  have e2 := sph_dpull hD hG w u z
  have e3 := sph_dpull hD hG z u w
  rw [sph_symm2 hfy w u] at e2
  rw [sph_symm2 hfy z u, sph_symm2 hfy z w] at e3
  have e4 : sphPull (fderiv ℝ f y) (sphGam f y u w) z
      = inner ℝ (fderiv ℝ (fderiv ℝ f) y u w) (fderiv ℝ f y z) :=
    sph_gam_spec (hi y hy) u w z
  have c1 : (inner ℝ (fderiv ℝ f y w) (fderiv ℝ (fderiv ℝ f) y u z) : ℝ)
      = inner ℝ (fderiv ℝ (fderiv ℝ f) y u z) (fderiv ℝ f y w) := real_inner_comm _ _
  rw [e1, e2, e3, e4]
  linarith

lemma sph_diffId [FiniteDimensional ℝ V] [CompleteSpace V] {f : V → E} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U)
    (hi : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) {y : V} (hy : y ∈ U) (u v w z : V) :
    (inner ℝ (fderiv ℝ f y (fderiv ℝ (sphGam f) y u v w)) (fderiv ℝ f y z) : ℝ)
      = inner ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y u v w) (fderiv ℝ f y z)
        + inner ℝ (fderiv ℝ (fderiv ℝ f) y v w) (fderiv ℝ (fderiv ℝ f) y u z)
        - inner ℝ (fderiv ℝ f y (sphGam f y v w)) (fderiv ℝ (fderiv ℝ f) y u z)
        - inner ℝ (fderiv ℝ (fderiv ℝ f) y u (sphGam f y v w)) (fderiv ℝ f y z) := by
  have hN := hU.mem_nhds hy
  have hD : DifferentiableAt ℝ (fderiv ℝ f) y :=
    sph_diffAt ((sph_D_smooth hU hf).contDiffAt hN)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) y :=
    sph_diffAt ((sph_D2_smooth hU hf).contDiffAt hN)
  have hGa : DifferentiableAt ℝ (sphGam f) y :=
    sph_diffAt ((sph_gam_smooth hU hf hi).contDiffAt hN)
  have hA := (sph_line hD u).clm_apply (sph_lineB hGa u v w)
  have hB := sph_lineA hD u z
  have hC := sph_lineB hD2 u v w
  have hL := sph_dinner hA hB
  have hR := sph_dinner hC hB
  have hev : (fun t : ℝ => (inner ℝ (fderiv ℝ (fderiv ℝ f) (y + t • u) v w)
        (fderiv ℝ f (y + t • u) z) : ℝ)) =ᶠ[nhds (0 : ℝ)]
      (fun t : ℝ => (inner ℝ (fderiv ℝ f (y + t • u) (sphGam f (y + t • u) v w))
        (fderiv ℝ f (y + t • u) z) : ℝ)) := by
    filter_upwards [sph_ev hU hy u] with t ht
    exact (sph_gam_spec (hi _ ht) v w z).symm
  have h := HasDerivAt.unique (HasDerivAt.congr_of_eventuallyEq hL hev) hR
  simp only [add_zero, zero_smul, inner_add_left] at h
  linarith

/-- The Gauss equation in coordinates. -/
lemma sph_gauss [FiniteDimensional ℝ V] [CompleteSpace V] {f : V → E} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U)
    (hi : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) {y : V} (hy : y ∈ U) (u v : V) :
    (inner ℝ (fderiv ℝ f y (fderiv ℝ (sphGam f) y u v v - fderiv ℝ (sphGam f) y v u v
        + sphGam f y u (sphGam f y v v) - sphGam f y v (sphGam f y u v)))
        (fderiv ℝ f y u) : ℝ)
      = inner ℝ (fderiv ℝ (fderiv ℝ f) y v v - fderiv ℝ f y (sphGam f y v v))
          (fderiv ℝ (fderiv ℝ f) y u u - fderiv ℝ f y (sphGam f y u u))
        - inner ℝ (fderiv ℝ (fderiv ℝ f) y u v - fderiv ℝ f y (sphGam f y u v))
          (fderiv ℝ (fderiv ℝ f) y u v - fderiv ℝ f y (sphGam f y u v)) := by
  have hN := hU.mem_nhds hy
  have hfy : ContDiffAt ℝ sphInf f y := hf.contDiffAt hN
  have hDy : ContDiffAt ℝ sphInf (fderiv ℝ f) y := (sph_D_smooth hU hf).contDiffAt hN
  have hiy := hi y hy
  have a1 := sph_diffId hU hf hi hy u v v u
  have a2 := sph_diffId hU hf hi hy v u v u
  have c1 := sph_gam_spec hiy u (sphGam f y v v) u
  have c2 := sph_gam_spec hiy v (sphGam f y u v) u
  have n2 := sph_gam_spec hiy v v (sphGam f y u u)
  have n3 := sph_gam_spec hiy u v (sphGam f y u v)
  have s3 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y v u v
      = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y u v v :=
    congrArg (fun T : V →L[ℝ] E => T v) (sph_symm2 hDy v u)
  rw [s3, sph_symm2 hfy v u] at a2
  simp only [map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left]
  linarith

lemma sph_unit1 {f : V → E} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U) (hn : ∀ y ∈ U, ‖f y‖ = 1)
    {y : V} (hy : y ∈ U) (u : V) :
    (inner ℝ (f y) (fderiv ℝ f y u) : ℝ) = 0 := by
  have hd : DifferentiableAt ℝ f y := sph_diffAt (hf.contDiffAt (hU.mem_nhds hy))
  have h1 := sph_dinner (sph_line hd u) (sph_line hd u)
  have hev : (fun t : ℝ => (inner ℝ (f (y + t • u)) (f (y + t • u)) : ℝ))
      =ᶠ[nhds (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [sph_ev hU hy u] with t ht
    exact (real_inner_self_eq_norm_sq (f (y + t • u))).trans (by rw [hn _ ht, one_pow])
  have h2 := HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (1 : ℝ)) hev
  have h := HasDerivAt.unique h1 h2
  simp only [add_zero, zero_smul] at h
  have hc : (inner ℝ (fderiv ℝ f y u) (f y) : ℝ) = inner ℝ (f y) (fderiv ℝ f y u) :=
    real_inner_comm _ _
  linarith

lemma sph_unit2 {f : V → E} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U) (hn : ∀ y ∈ U, ‖f y‖ = 1)
    {y : V} (hy : y ∈ U) (u w : V) :
    (inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y w) : ℝ)
      + inner ℝ (f y) (fderiv ℝ (fderiv ℝ f) y u w) = 0 := by
  have hN := hU.mem_nhds hy
  have hd : DifferentiableAt ℝ f y := sph_diffAt (hf.contDiffAt hN)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) y :=
    sph_diffAt ((sph_D_smooth hU hf).contDiffAt hN)
  have h1 := sph_dinner (sph_line hd u) (sph_lineA hD u w)
  have hev : (fun t : ℝ => (inner ℝ (f (y + t • u)) (fderiv ℝ f (y + t • u) w) : ℝ))
      =ᶠ[nhds (0 : ℝ)] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [sph_ev hU hy u] with t ht
    exact sph_unit1 hU hf hn ht w
  have h2 := HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hev
  have h := HasDerivAt.unique h1 h2
  simp only [add_zero, zero_smul] at h
  exact h

/-- Gram-Schmidt for a pair of vectors. -/
lemma sph_gs (D : V →L[ℝ] E) (hD : Function.Injective D) {u v : V}
    (h : LinearIndependent ℝ ![u, v]) :
    ∃ (a b : V) (s r c : ℝ), 0 < s ∧ 0 < r ∧ u = s • a ∧ v = r • b + c • a ∧
      ‖D a‖ = 1 ∧ ‖D b‖ = 1 ∧ (inner ℝ (D a) (D b) : ℝ) = 0 := by
  rw [LinearIndependent.pair_iff] at h
  have hpos : ∀ w : V, w ≠ 0 → 0 < ‖D w‖ := fun w hw =>
    norm_pos_iff.2 (fun h0 => hw (hD (by rw [h0, map_zero])))
  have hunit : ∀ w : V, w ≠ 0 → ‖D (‖D w‖⁻¹ • w)‖ = 1 := by
    intro w hw
    have hp := hpos w hw
    rw [map_smul, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hp.ne'
  have hu : u ≠ 0 := by
    intro h0
    have h1 := (h 1 0 (by simp [h0])).1
    exact one_ne_zero h1
  obtain ⟨a, ha⟩ : ∃ a : V, a = ‖D u‖⁻¹ • u := ⟨_, rfl⟩
  have hua : u = ‖D u‖ • a := by
    rw [ha, smul_smul, mul_inv_cancel₀ (hpos u hu).ne', one_smul]
  have hna : ‖D a‖ = 1 := by
    rw [ha]
    exact hunit u hu
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = inner ℝ (D a) (D v) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V, w = v - c • a := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : (c * ‖D u‖⁻¹) • u = v := by
      have h2 : v = c • a := sub_eq_zero.1 (hw.symm.trans h0)
      rw [← smul_smul, ← ha]
      exact h2.symm
    have h3 := (h (-(c * ‖D u‖⁻¹)) 1 (by
      rw [one_smul, neg_smul, h1]
      exact neg_add_cancel v)).2
    exact one_ne_zero h3
  have hab : (inner ℝ (D a) (D w) : ℝ) = 0 := by
    rw [hw, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hna, ← hc]
    ring
  refine ⟨a, ‖D w‖⁻¹ • w, ‖D u‖, ‖D w‖, c, hpos u hu, hpos w hw0, hua, ?_, hna,
    hunit w hw0, ?_⟩
  · have h4 : ‖D w‖ • (‖D w‖⁻¹ • w) = w := by
      rw [smul_smul, mul_inv_cancel₀ (hpos w hw0).ne', one_smul]
    rw [h4, hw]
    exact (sub_add_cancel v (c • a)).symm
  · rw [map_smul, real_inner_smul_right, hab, mul_zero]

/-- The algebraic core: small normal curvature in a unit sphere forces positive curvature. -/
lemma sph_pos (D : V →L[ℝ] E) (hD : Function.Injective D) (B : V →L[ℝ] V →L[ℝ] E)
    (hs : ∀ u v, B u v = B v u) (N : E) (hN : ‖N‖ = 1)
    (hBN : ∀ u v, (inner ℝ N (B u v) : ℝ) = - inner ℝ (D u) (D v))
    (hb : ∀ w, w ≠ 0 → ‖B w w‖ ^ 2 < (3 / 2 : ℝ) * ‖D w‖ ^ 4) {u v : V}
    (h : LinearIndependent ℝ ![u, v]) :
    0 < (inner ℝ (B v v) (B u u) : ℝ) - inner ℝ (B u v) (B u v) := by
  obtain ⟨a, b, s, r, c, hs0, hr0, hu, hv, ha, hb1, hab⟩ := sph_gs D hD h
  have hne : ∀ w : V, ‖D w‖ ^ 2 ≠ 0 → w ≠ 0 := by
    intro w hw h0
    apply hw
    simp [h0]
  have hp2 : ‖D (a + b)‖ ^ 2 = 2 := by
    rw [map_add, norm_add_sq_real, ha, hb1, hab]
    norm_num
  have hm2 : ‖D (a - b)‖ ^ 2 = 2 := by
    rw [map_sub, norm_sub_sq_real, ha, hb1, hab]
    norm_num
  have e1 : ‖B a a‖ ^ 2 < 3 / 2 := by
    have h1 := hb a (hne a (by rw [ha]; norm_num))
    rw [ha] at h1
    linarith
  have e2 : ‖B b b‖ ^ 2 < 3 / 2 := by
    have h1 := hb b (hne b (by rw [hb1]; norm_num))
    rw [hb1] at h1
    linarith
  have e3 : ‖B (a + b) (a + b)‖ ^ 2 < 6 := by
    have h1 := hb (a + b) (hne _ (by rw [hp2]; norm_num))
    have h2 : ‖D (a + b)‖ ^ 4 = 4 := by
      calc ‖D (a + b)‖ ^ 4 = (‖D (a + b)‖ ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hp2]; norm_num
    rw [h2] at h1
    linarith
  have e4 : ‖B (a - b) (a - b)‖ ^ 2 < 6 := by
    have h1 := hb (a - b) (hne _ (by rw [hm2]; norm_num))
    have h2 : ‖D (a - b)‖ ^ 4 = 4 := by
      calc ‖D (a - b)‖ ^ 4 = (‖D (a - b)‖ ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hm2]; norm_num
    rw [h2] at h1
    linarith
  have x3 : B (a + b) (a + b) = (B a a + B b b) + (2 : ℝ) • B a b := by
    simp only [map_add, ContinuousLinearMap.add_apply, hs b a]
    rw [two_smul]
    abel
  have x4 : B (a - b) (a - b) = (B a a + B b b) - (2 : ℝ) • B a b := by
    simp only [map_sub, ContinuousLinearMap.sub_apply, hs b a]
    rw [two_smul]
    abel
  have hq : ‖(2 : ℝ) • B a b‖ ^ 2 = 4 * ‖B a b‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    norm_num
  rw [x3, norm_add_sq_real, hq] at e3
  rw [x4, norm_sub_sq_real, hq] at e4
  have hxy := norm_add_sq_real (B a a) (B b b)
  have hNx : (inner ℝ N (B a a + B b b) : ℝ) = -2 := by
    rw [inner_add_right, hBN a a, hBN b b, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ha, hb1]
    norm_num
  have hCS := abs_real_inner_le_norm N (B a a + B b b)
  rw [hNx, hN, one_mul] at hCS
  have h2le : (2 : ℝ) ≤ ‖B a a + B b b‖ := by
    have h1 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h1] at hCS
    exact hCS
  have h4le : (4 : ℝ) ≤ ‖B a a + B b b‖ ^ 2 := by nlinarith
  have hkey : 0 < (inner ℝ (B a a) (B b b) : ℝ) - ‖B a b‖ ^ 2 := by linarith
  have hc1 : (inner ℝ (B a a) (B a b) : ℝ) = inner ℝ (B a b) (B a a) := real_inner_comm _ _
  have hc2 : (inner ℝ (B b b) (B a a) : ℝ) = inner ℝ (B a a) (B b b) := real_inner_comm _ _
  have hfin : (inner ℝ (B v v) (B u u) : ℝ) - inner ℝ (B u v) (B u v)
      = (s ^ 2 * r ^ 2) * ((inner ℝ (B a a) (B b b) : ℝ) - ‖B a b‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq (B a b), hu, hv]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hs b a, hc1, hc2]
    ring
  rw [hfin]
  exact mul_pos (mul_pos (pow_pos hs0 2) (pow_pos hr0 2)) hkey

/-- Small normal curvature of a spherical immersion gives positive sectional curvature. -/
lemma sph_local [FiniteDimensional ℝ V] [CompleteSpace V] {f : V → E} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ sphInf f U)
    (hi : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) (hn : ∀ y ∈ U, ‖f y‖ = 1)
    {y : V} (hy : y ∈ U)
    (hb : ∀ w : V, w ≠ 0 → ∃ z : V,
      ‖fderiv ℝ (fderiv ℝ f) y w w + fderiv ℝ f y z‖ ^ 2
        < (3 / 2 : ℝ) * ‖fderiv ℝ f y w‖ ^ 4)
    {u v : V} (h : LinearIndependent ℝ ![u, v]) :
    0 < (inner ℝ (fderiv ℝ f y (fderiv ℝ (sphGam f) y u v v - fderiv ℝ (sphGam f) y v u v
        + sphGam f y u (sphGam f y v v) - sphGam f y v (sphGam f y u v)))
        (fderiv ℝ f y u) : ℝ) := by
  have hfy : ContDiffAt ℝ sphInf f y := hf.contDiffAt (hU.mem_nhds hy)
  obtain ⟨T, hT⟩ : ∃ T : V →L[ℝ] V →L[ℝ] E, ∀ a b,
      T a b = fderiv ℝ (fderiv ℝ f) y a b :=
    ⟨fderiv ℝ (fderiv ℝ f) y, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : V →L[ℝ] V →L[ℝ] E, ∀ a b,
      P a b = fderiv ℝ f y (sphGam f y a b) :=
    ⟨sphPost (fderiv ℝ f y) (sphGam f y),
      fun a b => sphPost_apply (fderiv ℝ f y) (sphGam f y) a b⟩
  obtain ⟨B, hB⟩ : ∃ B : V →L[ℝ] V →L[ℝ] E, ∀ a b,
      B a b = fderiv ℝ (fderiv ℝ f) y a b - fderiv ℝ f y (sphGam f y a b) := by
    refine ⟨T - P, fun a b => ?_⟩
    have h1 : (T - P) a b = T a b - P a b := rfl
    rw [h1, hT a b, hP a b]
  have orth : ∀ a b z, (inner ℝ (B a b) (fderiv ℝ f y z) : ℝ) = 0 := by
    intro a b z
    rw [hB a b, inner_sub_left, sph_gam_spec (hi y hy) a b z, sub_self]
  have hs : ∀ a b, B a b = B b a := by
    intro a b
    rw [hB a b, hB b a, sphGam_apply f y a b, sphGam_apply f y b a, sph_symm2 hfy a b]
  have hBN : ∀ a b, (inner ℝ (f y) (B a b) : ℝ)
      = - inner ℝ (fderiv ℝ f y a) (fderiv ℝ f y b) := by
    intro a b
    have h1 := sph_unit1 hU hf hn hy (sphGam f y a b)
    have h2 := sph_unit2 hU hf hn hy a b
    rw [hB a b, inner_sub_right]
    linarith
  have hbd : ∀ w, w ≠ 0 → ‖B w w‖ ^ 2 < (3 / 2 : ℝ) * ‖fderiv ℝ f y w‖ ^ 4 := by
    intro w hw
    obtain ⟨z, hz⟩ := hb w hw
    have e : fderiv ℝ (fderiv ℝ f) y w w + fderiv ℝ f y z
        = B w w + fderiv ℝ f y (sphGam f y w w + z) := by
      rw [hB w w, map_add]
      abel
    rw [e, norm_add_sq_real, orth] at hz
    have h3 := sq_nonneg ‖fderiv ℝ f y (sphGam f y w w + z)‖
    linarith
  have hfinal := sph_pos (fderiv ℝ f y) (hi y hy) B hs (f y) (hn y hy) hBN hbd h
  rw [hB v v, hB u u, hB u v] at hfinal
  rw [sph_gauss hU hf hi hy u v]
  exact hfinal

end Generic

lemma sph_isManifold : IsManifold HopfI sphInf HopfM := by
  first
    | infer_instance
    | (haveI h1 : IsManifold (modelWithCornersSelf ℝ HopfE2) sphInf HopfS2 :=
         IsManifold.of_le (n := (⊤ : WithTop ℕ∞)) le_top
       exact IsManifold.prod HopfS2 HopfS2)

lemma sph_trans_diff (p : HopfM) {y : HopfV} (hy : y ∈ (extChartAt HopfI p).target)
    (q : HopfM) (hq : (extChartAt HopfI p).symm y = q) :
    DifferentiableAt ℝ ((extChartAt HopfI q) ∘ (extChartAt HopfI p).symm) y := by
  subst hq
  haveI := sph_isManifold
  have h1 : ContMDiffAt (modelWithCornersSelf ℝ HopfV) HopfI sphInf
      (extChartAt HopfI p).symm y :=
    (contMDiffOn_extChartAt_symm (I := HopfI) (n := sphInf) p).contMDiffAt
      ((isOpen_extChartAt_target (I := HopfI) p).mem_nhds hy)
  have h2 : ContMDiffAt HopfI (modelWithCornersSelf ℝ HopfV) sphInf
      (extChartAt HopfI ((extChartAt HopfI p).symm y)) ((extChartAt HopfI p).symm y) :=
    contMDiffAt_extChartAt
  have h3 := ContMDiffAt.comp y h2 h1
  exact sph_diffAt (contMDiffAt_iff_contDiffAt.mp h3)

section Maps

variable {n : ℕ}

lemma sph_chain (F : HopfM → EuclideanSpace ℝ (Fin n))
    (hF : ∀ p : HopfM, ContDiffOn ℝ sphInf (sphCoordMap F p) (extChartAt HopfI p).target)
    (p : HopfM) {y : HopfV} (hy : y ∈ (extChartAt HopfI p).target)
    (q : HopfM) (hq : (extChartAt HopfI p).symm y = q) :
    fderiv ℝ (sphCoordMap F p) y
      = (fderiv ℝ (sphCoordMap F q) (extChartAt HopfI q q)).comp
          (fderiv ℝ ((extChartAt HopfI q) ∘ (extChartAt HopfI p).symm) y) := by
  have hT := sph_trans_diff p hy q hq
  have hval : ((extChartAt HopfI q) ∘ (extChartAt HopfI p).symm) y = extChartAt HopfI q q := by
    rw [Function.comp_apply, hq]
  have hf0 : DifferentiableAt ℝ (sphCoordMap F q) (extChartAt HopfI q q) :=
    sph_diffAt ((hF q).contDiffAt
      ((isOpen_extChartAt_target (I := HopfI) q).mem_nhds (mem_extChartAt_target (I := HopfI) q)))
  have hf1 : HasFDerivAt (sphCoordMap F q)
      (fderiv ℝ (sphCoordMap F q) (extChartAt HopfI q q))
      (((extChartAt HopfI q) ∘ (extChartAt HopfI p).symm) y) := by
    rw [hval]
    exact hf0.hasFDerivAt
  have hev : sphCoordMap F p =ᶠ[nhds y]
      (sphCoordMap F q) ∘ ((extChartAt HopfI q) ∘ (extChartAt HopfI p).symm) := by
    have hc : ContinuousAt (extChartAt HopfI p).symm y :=
      continuousAt_extChartAt_symm'' (I := HopfI) hy
    have hs : (extChartAt HopfI q).source ∈ nhds ((extChartAt HopfI p).symm y) := by
      rw [hq]
      exact extChartAt_source_mem_nhds (I := HopfI) q
    filter_upwards [hc.preimage_mem_nhds hs] with y' hy'
    have h5 : (extChartAt HopfI q).symm
        ((extChartAt HopfI q) ((extChartAt HopfI p).symm y')) = (extChartAt HopfI p).symm y' :=
      (extChartAt HopfI q).left_inv hy'
    exact (congrArg F h5).symm
  rw [hev.fderiv_eq]
  exact (HasFDerivAt.comp y hf1 hT.hasFDerivAt).fderiv

/-- The metric on `S² × S²` induced by `F`. -/
def sphMetric (F : HopfM → EuclideanSpace ℝ (Fin n)) (x : HopfM) :
    HopfV →L[ℝ] HopfV →L[ℝ] ℝ :=
  sphPull (fderiv ℝ (sphCoordMap F x) (extChartAt HopfI x x))

lemma sph_coordMetric (F : HopfM → EuclideanSpace ℝ (Fin n))
    (hF : ∀ p : HopfM, ContDiffOn ℝ sphInf (sphCoordMap F p) (extChartAt HopfI p).target)
    (p : HopfM) {y : HopfV} (hy : y ∈ (extChartAt HopfI p).target) :
    hopfCoordMetric (sphMetric F) p y = sphPull (fderiv ℝ (sphCoordMap F p) y) := by
  rw [sph_chain F hF p hy ((extChartAt HopfI p).symm y) rfl]
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rfl

end Maps

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro n F hF hnorm
  unfold Hypothesis at H
  by_contra hcon
  have hb : ∀ (p : HopfM) (u : HopfV), u ≠ 0 → ∃ z : HopfV,
      ‖fderiv ℝ (fderiv ℝ (sphCoordMap F p)) (extChartAt HopfI p p) u u
          + fderiv ℝ (sphCoordMap F p) (extChartAt HopfI p p) z‖ ^ 2
        < (3 / 2 : ℝ) * ‖fderiv ℝ (sphCoordMap F p) (extChartAt HopfI p p) u‖ ^ 4 := by
    intro p u hu
    by_contra hz
    exact hcon ⟨p, u, hu, fun z => not_lt.1 (fun hlt => hz ⟨z, hlt⟩)⟩
  have hS : ∀ p : HopfM,
      ContDiffOn ℝ sphInf (sphCoordMap F p) (extChartAt HopfI p).target := fun p => (hF p).1
  have hI : ∀ p : HopfM, ∀ y ∈ (extChartAt HopfI p).target,
      Function.Injective (fderiv ℝ (sphCoordMap F p) y) := fun p => (hF p).2
  have hO : ∀ p : HopfM, IsOpen (extChartAt HopfI p).target :=
    fun p => isOpen_extChartAt_target (I := HopfI) p
  have hM : ∀ p : HopfM, extChartAt HopfI p p ∈ (extChartAt HopfI p).target :=
    fun p => mem_extChartAt_target (I := HopfI) p
  apply H
  refine ⟨sphMetric F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    exact sphPull_symm (fderiv ℝ (sphCoordMap F x) (extChartAt HopfI x x)) u v
  · intro x u hu
    exact sphPull_pos (fderiv ℝ (sphCoordMap F x) (extChartAt HopfI x x))
      (hI x _ (hM x)) u hu
  · intro p
    exact (sphPull_smooth (sph_D_smooth (hO p) (hS p))).congr
      (fun y hy => sph_coordMetric F hS p hy)
  · intro p
    refine ⟨sphGam (sphCoordMap F p), sph_gam_smooth (hO p) (hS p) (hI p), ?_, ?_⟩
    · intro y hy u w z
      have hloc : hopfCoordMetric (sphMetric F) p =ᶠ[nhds y]
          (fun y => sphPull (fderiv ℝ (sphCoordMap F p) y)) := by
        filter_upwards [(hO p).mem_nhds hy] with y' hy'
        exact sph_coordMetric F hS p hy'
      rw [hloc.fderiv_eq, sph_coordMetric F hS p hy]
      exact sph_christ (hO p) (hS p) (hI p) hy u w z
    · intro u v huv
      rw [sph_coordMetric F hS p (hM p)]
      exact sph_local (hO p) (hS p) (hI p) (fun y _ => hnorm _) (hM p) (hb p) huv
