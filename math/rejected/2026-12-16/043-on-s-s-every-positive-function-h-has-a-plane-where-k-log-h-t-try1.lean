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
/-- A function on `S² × S²` written in the chart at `p`. -/
def hopfCoordFun (h : HopfM → ℝ) (p : HopfM) (y : HopfV) : ℝ :=
  h ((extChartAt HopfI p).symm y)

/-- `h` is a smooth, everywhere positive function on `S² × S²`. -/
def HopfIsSmoothPositive (h : HopfM → ℝ) : Prop :=
  (∀ x, 0 < h x) ∧
  ∀ p : HopfM, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hopfCoordFun h p)
    (extChartAt HopfI p).target

/-- `Γ p` is the smooth field of Levi-Civita Christoffel symbols of `g` in the chart at `p`. -/
def HopfIsLeviCivita (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) : Prop :=
  ∀ p : HopfM,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Γ p) (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) (Γ p) (extChartAt HopfI p).target

/-- `N p` is the smooth gradient field of `h` for `g` in the chart at `p`. -/
def HopfIsGradient (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (h : HopfM → ℝ)
    (N : HopfM → HopfV → HopfV) : Prop :=
  ∀ p : HopfM,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (N p) (extChartAt HopfI p).target ∧
    ∀ y ∈ (extChartAt HopfI p).target, ∀ z : HopfV,
      hopfCoordMetric g p y (N p y) z = fderiv ℝ (hopfCoordFun h p) y z

/-- The inner product on the tangent space at `p`. -/
def hopfInner (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (p : HopfM) (u v : HopfV) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p) u v

/-- The curvature term `⟨R(u,v)v, u⟩` at `p`. -/
def hopfRm (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (p : HopfM) (u v : HopfV) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p)
    (hopfCoordCurv (Γ p) (extChartAt HopfI p p) u v v) u

/-- The Riemannian Hessian of `h` at `p`. -/
def hopfHess (h : HopfM → ℝ)
    (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (p : HopfM) (u v : HopfV) : ℝ :=
  fderiv ℝ (fderiv ℝ (hopfCoordFun h p)) (extChartAt HopfI p p) u v
    - fderiv ℝ (hopfCoordFun h p) (extChartAt HopfI p p) (Γ p (extChartAt HopfI p p) u v)

/-- The squared length of the gradient at `p`. -/
def hopfGradSq (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (N : HopfM → HopfV → HopfV) (p : HopfM) : ℝ :=
  hopfCoordMetric g p (extChartAt HopfI p p) (N p (extChartAt HopfI p p))
    (N p (extChartAt HopfI p p))

/-- For every smooth metric and every smooth positive function `h` on `S² × S²`, some tangent
plane has sectional curvature at most `|∇h|²/h² - (trace of Hess h on the plane)/h`
(written here without denominators, for a basis `u, v` of the plane). -/
def Result : Prop :=
  ∀ (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (h : HopfM → ℝ),
    HopfIsSmoothMetric g → HopfIsSmoothPositive h →
    ∀ (Γ : HopfM → HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (N : HopfM → HopfV → HopfV),
      HopfIsLeviCivita g Γ → HopfIsGradient g h N →
      ∃ (p : HopfM) (u v : HopfV), LinearIndependent ℝ ![u, v] ∧
        (h p) ^ 2 * hopfRm g Γ p u v
          + h p * (hopfInner g p v v * hopfHess h Γ p u u
              + hopfInner g p u u * hopfHess h Γ p v v
              - 2 * hopfInner g p u v * hopfHess h Γ p u v)
        ≤ hopfGradSq g N p *
            (hopfInner g p u u * hopfInner g p v v - (hopfInner g p u v) ^ 2)

-- @@ Proof
section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma cadd (p q : E →L[ℝ] F) (c : E) : (p + q) c = p c + q c := rfl
lemma csub (p q : E →L[ℝ] F) (c : E) : (p - q) c = p c - q c := rfl
lemma csmul (r : ℝ) (p : E →L[ℝ] F) (c : E) : (r • p) c = r • p c := rfl
lemma csr (p : E →L[ℝ] ℝ) (x : F) (c : E) : (p.smulRight x) c = p c • x := rfl
lemma czero (c : E) : (0 : E →L[ℝ] F) c = 0 := rfl
lemma ccomp (p : E →L[ℝ] F) (q : E →L[ℝ] E) (c : E) : (p.comp q) c = p (q c) := rfl
lemma cflip (p : E →L[ℝ] E →L[ℝ] F) (b a : E) : (p.flip b) a = p a b := rfl

lemma smul2_apply (r : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : E) :
    (r • (r • B)) a b = r * (r * B a b) := rfl

lemma bilin_smul (r : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) :
    (r • (r • B)).bilinearComp T T = r • (r • B.bilinearComp T T) := by
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  simp

lemma bilin_symm (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ a b, B a b = B b a) (T : E →L[ℝ] E)
    (a b : E) : B.bilinearComp T T a b = B.bilinearComp T T b a := by
  simp only [ContinuousLinearMap.bilinearComp_apply]
  exact hB _ _

/-- The algebraic correction term of the conformal change of connection. -/
def hopfK (G : E →L[ℝ] E →L[ℝ] ℝ) (n : E) (θ : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E ℝ E) ((1 : ℝ →L[ℝ] ℝ).smulRight n)).comp G
    - θ.smulRight (ContinuousLinearMap.id ℝ E)
    - (θ.smulRight (ContinuousLinearMap.id ℝ E)).flip

lemma hopfK_apply (G : E →L[ℝ] E →L[ℝ] ℝ) (n : E) (θ : E →L[ℝ] ℝ) (a b : E) :
    hopfK G n θ a b = G a b • n - θ a • b - θ b • a := by
  simp [hopfK]

/-- The connection coefficients of `H⁻² G`. -/
def cGam (G : E → E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E) (N : E → E)
    (x : E) : E →L[ℝ] E →L[ℝ] E :=
  Γ x + (H x)⁻¹ • hopfK (G x) (N x) (fderiv ℝ H x)

lemma cGam_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (N : E → E) (x b c : E) :
    cGam G H Γ N x b c =
      Γ x b c + (H x)⁻¹ • (G x b c • N x - fderiv ℝ H x b • c - fderiv ℝ H x c • b) := by
  simp only [cGam, cadd, csmul, hopfK_apply]

/-- Pure algebra behind the conformal change of curvature. -/
lemma alg (G : E →L[ℝ] E →L[ℝ] ℝ) (Gd : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E) (Γd : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (θ : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) (n : E) (nd : E →L[ℝ] E) (i : ℝ) (u v : E)
    (hs : ∀ a b, G a b = G b a)
    (hΓ : ∀ a b c, G (Γ a b) c = (1 / 2 : ℝ) * (Gd a b c + Gd b a c - Gd c a b))
    (hGd : ∀ a b c, Gd a b c = Gd a c b)
    (hn : ∀ z, G n z = θ z)
    (hnd : ∀ a z, Gd a n z + G (nd a) z = η a z) :
    G ((Γd u v v + ((-(θ u * i ^ 2)) • (G v v • n - θ v • v - θ v • v)
            + i • (Gd u v v • n + G v v • nd u - η u v • v - η u v • v)))
        - (Γd v u v + ((-(θ v * i ^ 2)) • (G u v • n - θ u • v - θ v • u)
            + i • (Gd v u v • n + G u v • nd v - η v u • v - η v v • u)))
        + (Γ u (Γ v v + i • (G v v • n - θ v • v - θ v • v))
            + i • (G u (Γ v v + i • (G v v • n - θ v • v - θ v • v)) • n
              - θ u • (Γ v v + i • (G v v • n - θ v • v - θ v • v))
              - θ (Γ v v + i • (G v v • n - θ v • v - θ v • v)) • u))
        - (Γ v (Γ u v + i • (G u v • n - θ u • v - θ v • u))
            + i • (G v (Γ u v + i • (G u v • n - θ u • v - θ v • u)) • n
              - θ v • (Γ u v + i • (G u v • n - θ u • v - θ v • u))
              - θ (Γ u v + i • (G u v • n - θ u • v - θ v • u)) • v))) u
      = G (Γd u v v - Γd v u v + Γ u (Γ v v) - Γ v (Γ u v)) u
        + i * (G v v * (η u u - θ (Γ u u)) + G u u * (η v v - θ (Γ v v))
            - 2 * G u v * (η u v - θ (Γ u v)))
        - i ^ 2 * (G n n * (G u u * G v v - (G u v) ^ 2)) := by
  have compat : ∀ a b c, Gd a b c = G (Γ a b) c + G (Γ a c) b := by
    intro a b c
    have h1 := hΓ a b c
    have h2 := hΓ a c b
    have h3 := hGd a b c
    linarith
  have tors : ∀ a b c, G (Γ a b) c = G (Γ b a) c := by
    intro a b c
    have h1 := hΓ a b c
    have h2 := hΓ b a c
    have h3 := hGd c a b
    linarith
  have hGn : ∀ z, G z n = θ z := fun z => by rw [hs z n, hn z]
  have ndu : G (nd u) u = η u u - G (Γ u n) u - θ (Γ u u) := by
    have h1 := hnd u u
    have h2 := compat u n u
    have h3 := hGn (Γ u u)
    linarith
  have ndv : G (nd v) u = η v u - G (Γ v n) u - θ (Γ u v) := by
    have h1 := hnd v u
    have h2 := compat v n u
    have h3 := hGn (Γ u v)
    have h4 := tors v u n
    linarith
  have g1 : Gd u v v = 2 * G (Γ u v) v := by
    have h1 := compat u v v
    linarith
  have g2 : Gd v u v = G (Γ u v) v + G (Γ v v) u := by
    have h1 := compat v u v
    have h2 := tors v u v
    linarith
  have g3 : G v u = G u v := hs v u
  have g4 : G u (Γ v v) = G (Γ v v) u := hs _ _
  have g5 : G v (Γ u v) = G (Γ u v) v := hs _ _
  have g8 : G (Γ v u) u = G (Γ u v) u := tors v u u
  simp only [cadd, csub, csmul, map_add, map_sub, map_smul, smul_eq_mul]
  simp only [ndu, ndv, g1, g2, g3, g4, g5, g8, hn, hGn]
  ring

lemma num (t i R S Q : ℝ) (hi : 0 < i) (h1 : i * t = 1) (h : Q < t ^ 2 * R + t * S) :
    0 < R + i * S - i ^ 2 * Q := by
  have e : R + i * S - i ^ 2 * Q = i ^ 2 * (t ^ 2 * R + t * S - Q) := by
    linear_combination (-(R * (i * t + 1) + i * S)) * h1
  rw [e]
  exact mul_pos (pow_pos hi 2) (by linarith)

lemma diffAt {f : E → F} {U : Set E} {y : E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) (hy : y ∈ U) :
    DifferentiableAt ℝ f y := by
  have h1 : ContDiffOn ℝ 1 f U := hf.of_le (by
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have h2 : ContDiffAt ℝ 1 f y := h1.contDiffAt (hU.mem_nhds hy)
  exact h2.differentiableAt (by
    first
      | exact one_ne_zero
      | exact le_rfl)

lemma smooth_fderiv {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) U :=
  hf.fderiv_of_isOpen hU (by exact le_rfl)

lemma add_rule {f g : E → F} {f' g' : E →L[ℝ] F} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun x => f x + g x) (f' + g') y := hf.add hg

lemma sub_rule {f g : E → F} {f' g' : E →L[ℝ] F} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun x => f x - g x) (f' - g') y := hf.sub hg

lemma smul_rule {f : E → ℝ} {g : E → F} {f' : E →L[ℝ] ℝ} {g' : E →L[ℝ] F} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun x => f x • g x) (f y • g' + f'.smulRight (g y)) y := hf.smul hg

lemma smulc_rule {f : E → ℝ} {f' : E →L[ℝ] ℝ} {y : E}
    (hf : HasFDerivAt f f' y) (e : F) :
    HasFDerivAt (fun x => f x • e) (f'.smulRight e) y := hf.smul_const e

lemma mul_rule {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun x => f x * g x) (f y • g' + g y • f') y := hf.mul hg

lemma fderiv_app1 {Φ : E → E →L[ℝ] F} {y : E} (h : DifferentiableAt ℝ Φ y) (a b : E) :
    fderiv ℝ Φ y a b = fderiv ℝ (fun x => Φ x b) y a := by
  have h0 := h.hasFDerivAt.clm_apply (hasFDerivAt_const b y)
  have h1 : HasFDerivAt (fun x => Φ x b) _ y := h0
  rw [h1.fderiv]
  simp only [cadd, ccomp, cflip, czero, map_zero, zero_add]

lemma fderiv_app2 {Φ : E → E →L[ℝ] E →L[ℝ] F} {y : E} (h : DifferentiableAt ℝ Φ y)
    (a b c : E) :
    fderiv ℝ Φ y a b c = fderiv ℝ (fun x => Φ x b c) y a := by
  have hb : DifferentiableAt ℝ (fun x => Φ x b) y :=
    h.clm_apply (differentiableAt_const b)
  rw [fderiv_app1 h a b, fderiv_app1 hb a c]

lemma app_rule {Φ : E → E →L[ℝ] F} {M : E → E} {y : E} (hΦ : DifferentiableAt ℝ Φ y)
    (hM : DifferentiableAt ℝ M y) (a : E) :
    fderiv ℝ (fun x => Φ x (M x)) y a =
      fderiv ℝ Φ y a (M y) + Φ y (fderiv ℝ M y a) := by
  have h0 := hΦ.hasFDerivAt.clm_apply hM.hasFDerivAt
  have h1 : HasFDerivAt (fun x => Φ x (M x)) _ y := h0
  rw [h1.fderiv]
  simp only [cadd, ccomp, cflip]
  exact add_comm _ _

lemma hess_const (f : E → ℝ) (hf : ∀ y, fderiv ℝ f y = 0) (y a b c : E) :
    fderiv ℝ (fderiv ℝ f) y a b - fderiv ℝ f y c = 0 := by
  have h1 : fderiv ℝ f = fun _ => (0 : E →L[ℝ] ℝ) := funext hf
  rw [h1, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) y).fderiv]
  simp

/-- Local data: a metric, a nonvanishing function, the connection and the gradient. -/
structure ConfData (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (N : E → E) : Prop where
  hU : IsOpen U
  hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U
  hH : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H U
  hΓ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ U
  hN : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) N U
  ne : ∀ y ∈ U, H y ≠ 0
  sym : ∀ y ∈ U, ∀ a b, G y a b = G y b a
  chr : ∀ y ∈ U, ∀ a b c, G y (Γ y a b) c =
    (1 / 2 : ℝ) * (fderiv ℝ G y a b c + fderiv ℝ G y b a c - fderiv ℝ G y c a b)
  grad : ∀ y ∈ U, ∀ z, G y (N y) z = fderiv ℝ H y z

variable {U : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {H : E → ℝ}
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {N : E → E}

lemma conf_smooth [FiniteDimensional ℝ E]
    (hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U)
    (hH : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H U) (hne : ∀ y ∈ U, H y ≠ 0) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (H x)⁻¹ • ((H x)⁻¹ • G x)) U := by
  have hi : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (H x)⁻¹) U := hH.inv hne
  refine contDiffOn_clm_apply.2 fun b => contDiffOn_clm_apply.2 fun c => ?_
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => G x b c) U :=
    (hG.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have key0 := hi.mul (hi.mul h1)
  have key : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (H x)⁻¹ * ((H x)⁻¹ * G x b c)) U := key0
  exact key.congr fun x _ => smul2_apply (H x)⁻¹ (G x) b c

lemma cGam_smooth [FiniteDimensional ℝ E] (D : ConfData U G H Γ N) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cGam G H Γ N) U := by
  have hd := smooth_fderiv D.hU D.hH
  have hi : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (H x)⁻¹) U := D.hH.inv D.ne
  refine contDiffOn_clm_apply.2 fun b => contDiffOn_clm_apply.2 fun c => ?_
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => G x b c) U :=
    (D.hG.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => Γ x b c) U :=
    (D.hΓ.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h3 : ∀ a : E, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => fderiv ℝ H x a) U :=
    fun a => hd.clm_apply contDiffOn_const
  have h4 : ∀ a e : E, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => fderiv ℝ H x a • e) U := fun a e => (h3 a).smul contDiffOn_const
  have key : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => Γ x b c + (H x)⁻¹ • (G x b c • N x - fderiv ℝ H x b • c
        - fderiv ℝ H x c • b)) U :=
    h2.add (hi.smul (((h1.smul D.hN).sub (h4 b c)).sub (h4 c b)))
  exact key.congr fun x _ => cGam_apply G H Γ N x b c

lemma inv_deriv (D : ConfData U G H Γ N) {y : E} (hy : y ∈ U) :
    HasFDerivAt (fun x => (H x)⁻¹) ((-((H y) ^ 2)⁻¹) • fderiv ℝ H y) y := by
  have h0 := HasDerivAt.comp_hasFDerivAt y (hasDerivAt_inv (D.ne y hy))
    (diffAt D.hU D.hH hy).hasFDerivAt
  exact h0

lemma dGconf [FiniteDimensional ℝ E] (D : ConfData U G H Γ N) {y : E} (hy : y ∈ U)
    (a b c : E) :
    fderiv ℝ (fun x => (H x)⁻¹ • ((H x)⁻¹ • G x)) y a b c =
      (H y)⁻¹ * ((H y)⁻¹ * fderiv ℝ G y a b c)
        - 2 * ((H y)⁻¹) ^ 3 * fderiv ℝ H y a * G y b c := by
  have hI := inv_deriv D hy
  have dG := diffAt D.hU D.hG hy
  have dC := diffAt D.hU (conf_smooth D.hG D.hH D.ne) hy
  have d2 : DifferentiableAt ℝ (fun x => G x b c) y :=
    (dG.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  have hT0 := mul_rule hI (mul_rule hI d2.hasFDerivAt)
  have hT : HasFDerivAt (fun x => (H x)⁻¹ * ((H x)⁻¹ * G x b c)) _ y := hT0
  have hfun : (fun x => ((H x)⁻¹ • ((H x)⁻¹ • G x)) b c) =
      (fun x => (H x)⁻¹ * ((H x)⁻¹ * G x b c)) :=
    funext fun x => smul2_apply (H x)⁻¹ (G x) b c
  have e1 : fderiv ℝ (fun x => (H x)⁻¹ • ((H x)⁻¹ • G x)) y a b c =
      fderiv ℝ (fun x => ((H x)⁻¹ • ((H x)⁻¹ • G x)) b c) y a := fderiv_app2 dC a b c
  rw [e1, hfun, hT.fderiv, fderiv_app2 dG a b c]
  simp only [cadd, csmul, smul_eq_mul]
  ring

lemma cGam_christ [FiniteDimensional ℝ E] (D : ConfData U G H Γ N) {y : E} (hy : y ∈ U)
    (a b c : E) :
    ((H y)⁻¹ • ((H y)⁻¹ • G y)) (cGam G H Γ N y a b) c =
      (1 / 2 : ℝ) * (fderiv ℝ (fun x => (H x)⁻¹ • ((H x)⁻¹ • G x)) y a b c
        + fderiv ℝ (fun x => (H x)⁻¹ • ((H x)⁻¹ • G x)) y b a c
        - fderiv ℝ (fun x => (H x)⁻¹ • ((H x)⁻¹ • G x)) y c a b) := by
  rw [dGconf D hy a b c, dGconf D hy b a c, dGconf D hy c a b, smul2_apply, cGam_apply]
  have h1 := D.chr y hy a b c
  have h2 := D.grad y hy c
  simp only [map_add, map_sub, map_smul, cadd, csub, csmul, smul_eq_mul]
  rw [h1, h2]
  ring

set_option maxHeartbeats 1000000 in
lemma dGam [FiniteDimensional ℝ E] (D : ConfData U G H Γ N) {y : E} (hy : y ∈ U)
    (a b c : E) :
    fderiv ℝ (cGam G H Γ N) y a b c =
      fderiv ℝ Γ y a b c
        + ((-(fderiv ℝ H y a * ((H y)⁻¹) ^ 2)) •
              (G y b c • N y - fderiv ℝ H y b • c - fderiv ℝ H y c • b)
            + (H y)⁻¹ • (fderiv ℝ G y a b c • N y + G y b c • fderiv ℝ N y a
              - fderiv ℝ (fderiv ℝ H) y a b • c - fderiv ℝ (fderiv ℝ H) y a c • b)) := by
  have hI := inv_deriv D hy
  have dΓ := diffAt D.hU D.hΓ hy
  have dG := diffAt D.hU D.hG hy
  have dN := diffAt D.hU D.hN hy
  have dd := diffAt D.hU (smooth_fderiv D.hU D.hH) hy
  have dC := diffAt D.hU (cGam_smooth D) hy
  have d1 : DifferentiableAt ℝ (fun x => Γ x b c) y :=
    (dΓ.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  have d2 : DifferentiableAt ℝ (fun x => G x b c) y :=
    (dG.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  have d3 : ∀ e : E, DifferentiableAt ℝ (fun x => fderiv ℝ H x e) y :=
    fun e => dd.clm_apply (differentiableAt_const e)
  have t1 := smul_rule d2.hasFDerivAt dN.hasFDerivAt
  have t2 := smulc_rule (d3 b).hasFDerivAt c
  have t3 := smulc_rule (d3 c).hasFDerivAt b
  have hT0 := add_rule d1.hasFDerivAt (smul_rule hI (sub_rule (sub_rule t1 t2) t3))
  have hT : HasFDerivAt (fun x => Γ x b c + (H x)⁻¹ • (G x b c • N x - fderiv ℝ H x b • c
        - fderiv ℝ H x c • b)) _ y := hT0
  have hfun : (fun x => cGam G H Γ N x b c) =
      (fun x => Γ x b c + (H x)⁻¹ • (G x b c • N x - fderiv ℝ H x b • c
        - fderiv ℝ H x c • b)) := funext fun x => cGam_apply G H Γ N x b c
  rw [fderiv_app2 dC a b c, hfun, hT.fderiv, fderiv_app2 dΓ a b c, fderiv_app2 dG a b c,
    fderiv_app1 dd a b, fderiv_app1 dd a c]
  simp only [cadd, csub, csmul, csr, smul_eq_mul]
  first
    | module
    | (match_scalars <;> ring)

lemma dG_symm (D : ConfData U G H Γ N) {y : E} (hy : y ∈ U) (a b c : E) :
    fderiv ℝ G y a b c = fderiv ℝ G y a c b := by
  have dG := diffAt D.hU D.hG hy
  have e : (fun x => G x b c) =ᶠ[nhds y] (fun x => G x c b) :=
    Filter.eventually_of_mem (D.hU.mem_nhds hy) (fun x hx => D.sym x hx b c)
  rw [fderiv_app2 dG a b c, fderiv_app2 dG a c b, e.fderiv_eq]

lemma dN_rel (D : ConfData U G H Γ N) {y : E} (hy : y ∈ U) (a z : E) :
    fderiv ℝ G y a (N y) z + G y (fderiv ℝ N y a) z = fderiv ℝ (fderiv ℝ H) y a z := by
  have dG := diffAt D.hU D.hG hy
  have dN := diffAt D.hU D.hN hy
  have dd := diffAt D.hU (smooth_fderiv D.hU D.hH) hy
  have e : (fun x => G x (N x) z) =ᶠ[nhds y] (fun x => fderiv ℝ H x z) :=
    Filter.eventually_of_mem (D.hU.mem_nhds hy) (fun x hx => D.grad x hx z)
  have hP : DifferentiableAt ℝ (fun x => G x (N x)) y := dG.clm_apply dN
  have h1 : fderiv ℝ (fun x => G x (N x)) y a z =
      fderiv ℝ (fun x => G x (N x) z) y a := fderiv_app1 hP a z
  have h2 : fderiv ℝ (fun x => G x (N x)) y a =
      fderiv ℝ G y a (N y) + G y (fderiv ℝ N y a) := app_rule dG dN a
  have h5 : fderiv ℝ (fun x => G x (N x) z) y a =
      fderiv ℝ (fun x => fderiv ℝ H x z) y a := by
    rw [e.fderiv_eq]
  have h6 : fderiv ℝ (fun x => G x (N x)) y a z =
      fderiv ℝ G y a (N y) z + G y (fderiv ℝ N y a) z := by
    rw [h2, cadd]
  have h7 : fderiv ℝ (fderiv ℝ H) y a z =
      fderiv ℝ (fun x => fderiv ℝ H x z) y a := fderiv_app1 dd a z
  exact h6.symm.trans (h1.trans (h5.trans h7.symm))

set_option maxHeartbeats 1000000 in
lemma conf_curv [FiniteDimensional ℝ E] (D : ConfData U G H Γ N) {y : E} (hy : y ∈ U)
    (u v : E) :
    G y (fderiv ℝ (cGam G H Γ N) y u v v - fderiv ℝ (cGam G H Γ N) y v u v
        + cGam G H Γ N y u (cGam G H Γ N y v v)
        - cGam G H Γ N y v (cGam G H Γ N y u v)) u
      = G y (fderiv ℝ Γ y u v v - fderiv ℝ Γ y v u v + Γ y u (Γ y v v) - Γ y v (Γ y u v)) u
        + (H y)⁻¹ *
          (G y v v * (fderiv ℝ (fderiv ℝ H) y u u - fderiv ℝ H y (Γ y u u))
            + G y u u * (fderiv ℝ (fderiv ℝ H) y v v - fderiv ℝ H y (Γ y v v))
            - 2 * G y u v * (fderiv ℝ (fderiv ℝ H) y u v - fderiv ℝ H y (Γ y u v)))
        - ((H y)⁻¹) ^ 2 *
          (G y (N y) (N y) * (G y u u * G y v v - (G y u v) ^ 2)) := by
  rw [dGam D hy u v v, dGam D hy v u v]
  simp only [cGam_apply]
  exact alg (G y) (fderiv ℝ G y) (Γ y) (fderiv ℝ Γ y) (fderiv ℝ H y)
    (fderiv ℝ (fderiv ℝ H) y) (N y) (fderiv ℝ N y) (H y)⁻¹ u v
    (D.sym y hy) (D.chr y hy) (dG_symm D hy) (D.grad y hy) (dN_rel D hy)

end Generic

/-- The conformally changed metric `h⁻² g`. -/
def hopfConf (h : HopfM → ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) :
    HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ :=
  fun x => (h x)⁻¹ • ((h x)⁻¹ • g x)

lemma hopfConf_apply (h : HopfM → ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (x : HopfM) (u v : HopfV) :
    hopfConf h g x u v = (h x)⁻¹ * ((h x)⁻¹ * g x u v) :=
  smul2_apply (h x)⁻¹ (g x) u v

lemma hopfCoordMetric_conf (h : HopfM → ℝ) (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (p : HopfM) (y : HopfV) :
    hopfCoordMetric (hopfConf h g) p y =
      (hopfCoordFun h p y)⁻¹ • ((hopfCoordFun h p y)⁻¹ • hopfCoordMetric g p y) :=
  bilin_smul (h ((extChartAt HopfI p).symm y))⁻¹ (g ((extChartAt HopfI p).symm y))
    (fderiv ℝ ((extChartAt HopfI ((extChartAt HopfI p).symm y)) ∘
      (extChartAt HopfI p).symm) y)

lemma hopfCoordFun_center (h : HopfM → ℝ) (p : HopfM) :
    hopfCoordFun h p (extChartAt HopfI p p) = h p := by
  have e : (extChartAt HopfI p).symm (extChartAt HopfI p p) = p := by
    first
      | exact extChartAt_to_inv (I := HopfI) p
      | simp
  exact congrArg h e

lemma hopf_center_mem (p : HopfM) :
    extChartAt HopfI p p ∈ (extChartAt HopfI p).target := by
  first
    | exact mem_extChartAt_target (I := HopfI) p
    | simp

set_option maxHeartbeats 2000000 in
theorem main : Hypothesis → Result := by
  intro hyp g h hg hh Γ N hΓ hN
  by_contra hcon
  have hcon' : ∀ (p : HopfM) (u v : HopfV), LinearIndependent ℝ ![u, v] →
      hopfGradSq g N p *
          (hopfInner g p u u * hopfInner g p v v - (hopfInner g p u v) ^ 2)
        < (h p) ^ 2 * hopfRm g Γ p u v
          + h p * (hopfInner g p v v * hopfHess h Γ p u u
              + hopfInner g p u u * hopfHess h Γ p v v
              - 2 * hopfInner g p u v * hopfHess h Γ p u v) := by
    intro p u v huv
    by_contra hle
    exact hcon ⟨p, u, v, huv, not_lt.mp hle⟩
  have hne : ∀ (p : HopfM), ∀ y ∈ (extChartAt HopfI p).target, hopfCoordFun h p y ≠ 0 :=
    fun p y _ => (hh.1 ((extChartAt HopfI p).symm y)).ne'
  have hD : ∀ p : HopfM, ConfData (extChartAt HopfI p).target (hopfCoordMetric g p)
      (hopfCoordFun h p) (Γ p) (N p) := fun p =>
    { hU := isOpen_extChartAt_target (I := HopfI) p
      hG := hg.2.2 p
      hH := hh.2 p
      hΓ := (hΓ p).1
      hN := (hN p).1
      ne := hne p
      sym := fun y _ a b =>
        bilin_symm (g ((extChartAt HopfI p).symm y)) (hg.1 _) _ a b
      chr := (hΓ p).2
      grad := (hN p).2 }
  have hfun : ∀ p : HopfM, hopfCoordMetric (hopfConf h g) p =
      fun y => (hopfCoordFun h p y)⁻¹ • ((hopfCoordFun h p y)⁻¹ • hopfCoordMetric g p y) :=
    fun p => funext fun y => hopfCoordMetric_conf h g p y
  apply hyp
  refine ⟨hopfConf h g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u v
    rw [hopfConf_apply, hopfConf_apply, hg.1 x u v]
  · intro x u hu
    rw [hopfConf_apply]
    have h1 : 0 < (h x)⁻¹ := inv_pos.2 (hh.1 x)
    exact mul_pos h1 (mul_pos h1 (hg.2.1 x u hu))
  · intro p
    rw [hfun p]
    exact conf_smooth (hg.2.2 p) (hh.2 p) (hne p)
  · intro p
    refine ⟨cGam (hopfCoordMetric g p) (hopfCoordFun h p) (Γ p) (N p),
      cGam_smooth (hD p), ?_, ?_⟩
    · intro y hy a b c
      rw [hfun p]
      exact cGam_christ (hD p) hy a b c
    · intro u v huv
      have hy := hopf_center_mem p
      have hc := hcon' p u v huv
      have hp := hopfCoordFun_center h p
      have hi : 0 < (hopfCoordFun h p (extChartAt HopfI p p))⁻¹ := by
        rw [hp]
        exact inv_pos.2 (hh.1 p)
      have h1 : (hopfCoordFun h p (extChartAt HopfI p p))⁻¹ * h p = 1 := by
        rw [hp]
        exact inv_mul_cancel₀ (hh.1 p).ne'
      have e0 : ∀ a b : HopfV,
          hopfCoordMetric (hopfConf h g) p (extChartAt HopfI p p) a b =
            (hopfCoordFun h p (extChartAt HopfI p p))⁻¹ *
              ((hopfCoordFun h p (extChartAt HopfI p p))⁻¹ *
                hopfCoordMetric g p (extChartAt HopfI p p) a b) := fun a b =>
        (congrArg (fun B : HopfV →L[ℝ] HopfV →L[ℝ] ℝ => B a b)
          (hopfCoordMetric_conf h g p (extChartAt HopfI p p))).trans
          (smul2_apply (hopfCoordFun h p (extChartAt HopfI p p))⁻¹
            (hopfCoordMetric g p (extChartAt HopfI p p)) a b)
      rw [e0]
      refine mul_pos hi (mul_pos hi ?_)
      have key := conf_curv (hD p) hy u v
      refine lt_of_lt_of_eq ?_ key.symm
      exact num (h p) _ _ _ _ hi h1 hc

set_option maxHeartbeats 1000000 in
theorem reverse : Result → Hypothesis := by
  intro hr hex
  obtain ⟨g, hg, hpos⟩ := hex
  unfold HopfPositiveSectional at hpos
  choose Γ hΓs hΓc hΓp using hpos
  have hd : ∀ (p : HopfM) (y : HopfV),
      fderiv ℝ (hopfCoordFun (fun _ => (1 : ℝ)) p) y = 0 :=
    fun p y => (hasFDerivAt_const (1 : ℝ) y).fderiv
  have hsm : HopfIsSmoothPositive (fun _ => (1 : ℝ)) :=
    ⟨fun _ => one_pos, fun p => contDiffOn_const (c := (1 : ℝ))⟩
  have hgr : HopfIsGradient g (fun _ => (1 : ℝ)) (fun _ _ => (0 : HopfV)) := by
    intro p
    refine ⟨contDiffOn_const, ?_⟩
    intro y _ z
    have e1 : hopfCoordMetric g p y (0 : HopfV) = 0 := map_zero _
    show hopfCoordMetric g p y (0 : HopfV) z =
      fderiv ℝ (hopfCoordFun (fun _ => (1 : ℝ)) p) y z
    rw [e1, hd p y]
  have hlc : HopfIsLeviCivita g Γ := fun p => ⟨hΓs p, hΓc p⟩
  obtain ⟨p, u, v, huv, hle⟩ :=
    hr g (fun _ => (1 : ℝ)) hg hsm Γ (fun _ _ => (0 : HopfV)) hlc hgr
  have hH : ∀ a b : HopfV, hopfHess (fun _ => (1 : ℝ)) Γ p a b = 0 := fun a b =>
    hess_const (hopfCoordFun (fun _ => (1 : ℝ)) p) (hd p) (extChartAt HopfI p p) a b _
  have hG : hopfGradSq g (fun _ _ => (0 : HopfV)) p = 0 := by
    have e1 : hopfCoordMetric g p (extChartAt HopfI p p) (0 : HopfV) (0 : HopfV) = 0 :=
      map_zero _
    exact e1
  have hle' : (1 : ℝ) ^ 2 * hopfRm g Γ p u v
      + 1 * (hopfInner g p v v * hopfHess (fun _ => (1 : ℝ)) Γ p u u
          + hopfInner g p u u * hopfHess (fun _ => (1 : ℝ)) Γ p v v
          - 2 * hopfInner g p u v * hopfHess (fun _ => (1 : ℝ)) Γ p u v)
      ≤ hopfGradSq g (fun _ _ => (0 : HopfV)) p *
          (hopfInner g p u u * hopfInner g p v v - (hopfInner g p u v) ^ 2) := hle
  rw [hH u u, hH v v, hH u v, hG] at hle'
  have hp : 0 < hopfRm g Γ p u v := hΓp p u v huv
  have hz : hopfRm g Γ p u v ≤ 0 := by
    first
      | linarith
      | simpa using hle'
  exact absurd hp (not_lt.mpr hz)
