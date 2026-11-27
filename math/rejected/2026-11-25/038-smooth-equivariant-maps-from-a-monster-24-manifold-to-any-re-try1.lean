-- @@ Hyp
/-- Model space of 24-dimensional manifolds. -/
abbrev E24 : Type := EuclideanSpace ℝ (Fin 24)

abbrev I24 : ModelWithCorners ℝ E24 E24 := modelWithCornersSelf ℝ E24

/-- The order of the Monster. -/
def monsterOrder : ℕ :=
  2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71

/-- The Monster is, up to isomorphism, the unique finite simple group of its order. -/
def IsMonster (G : Type) [Group G] : Prop :=
  Finite G ∧ IsSimpleGroup G ∧ Nat.card G = monsterOrder

/-- Existence of a string structure: the pullback of the tangent bundle to every finite
simplicial complex of dimension at most 4 is trivial (has a continuous global frame).
By obstruction theory this says `w₁ = 0`, `w₂ = 0` and `p₁/2 = 0` integrally. -/
def IsStringManifold (M : Type) [TopologicalSpace M] [ChartedSpace E24 M]
    [IsManifold I24 1 M] : Prop :=
  ∀ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
    K.faces.Finite → (∀ s ∈ K.faces, s.card ≤ 5) →
    ∀ φ : K.space → M, Continuous φ →
      ∃ s : (x : K.space) → Fin 24 → TangentSpace I24 (φ x),
        (∀ i, Continuous fun x => (⟨φ x, s x i⟩ : TangentBundle I24 M)) ∧
        ∀ x, LinearIndependent ℝ (s x)

section Genera

variable {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] {N : ℕ}

/-- The image in Euclidean space of a tangent frame under the differential of `f`. -/
def push (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) (i : Fin 24) :
    EuclideanSpace ℝ (Fin N) :=
  mfderiv I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) f p (v p i)

/-- `v` is a pointwise choice of frame, orthonormal for the metric induced by `f`, whose
unit 24-vector `v₁ ∧ ... ∧ v₂₄` is continuous, i.e. `v` determines an orientation of `M`.
The frame itself need not be continuous. -/
structure IsOrientedFrame (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) : Prop where
  orthonormal : ∀ p, Orthonormal ℝ (push f v p)
  orientation : ∀ w : Fin 24 → EuclideanSpace ℝ (Fin N),
    Continuous fun p : M =>
      Matrix.det (Matrix.of fun i j : Fin 24 => (inner ℝ (push f v p i) (w j) : ℝ))

/-- The exterior algebra of the cotangent space, in the coordinates of the frame. -/
abbrev Gr : Type := ExteriorAlgebra ℝ (Fin 24 → ℝ)

/-- The coframe dual to the frame. -/
def theta (i : Fin 24) : Gr := ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ) : Fin 24 → ℝ)

def topFamily : ∀ i : ℕ, (Fin 24 → ℝ) [⋀^Fin i]→ₗ[ℝ] ℝ := fun i =>
  if h : i = 24 then by
    subst h
    exact Matrix.detRowAlternating
  else 0

/-- Coefficient of `θ₁ ∧ ... ∧ θ₂₄`. -/
def topCoeff : Gr →ₗ[ℝ] ℝ := ExteriorAlgebra.liftAlternating topFamily

/-- Matrix of the orthogonal projection onto the tangent space. -/
def projM (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b => ∑ i : Fin 24, push f v p i a * push f v p i b

/-- Derivative of an entry of the projection along the `i`-th frame vector. -/
def dProjCoeff (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) (a b : Fin N) (i : Fin 24) : ℝ :=
  mfderiv I24 (modelWithCornersSelf ℝ ℝ) (fun q : M => projM f v q a b) p (v p i)

/-- The matrix of 1-forms `dP`. -/
def dProj (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) : Matrix (Fin N) (Fin N) Gr :=
  Matrix.of fun a b => ∑ i : Fin 24, dProjCoeff f v p a b i • theta i

/-- Curvature `P dP ∧ dP P` of the Levi-Civita connection `P d`. -/
def curv (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) : Matrix (Fin N) (Fin N) Gr :=
  (projM f v p).map (algebraMap ℝ Gr) * dProj f v p * dProj f v p *
    (projM f v p).map (algebraMap ℝ Gr)

/-- Chern-Weil form of the power sum `∑ xᵢ^(2k)` of the Pontryagin roots:
half the trace of `(i Ω / 2π)^(2k)`. -/
def powerSumForm (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) (k : ℕ) : Gr :=
  ((-1 : ℝ) ^ k / (2 * (2 * Real.pi) ^ (2 * k))) • Matrix.trace (curv f v p ^ (2 * k))

/-- Logarithm of the A-hat form, from
`log ((x/2) / sinh (x/2)) = - ∑ B_{2k} x^{2k} / (2k (2k)!)`. -/
def logAhatForm (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) : Gr :=
  ∑ k ∈ Finset.Icc 1 6,
    (-((bernoulli (2 * k) : ℚ) : ℝ) / ((2 * (k : ℝ)) * ((Nat.factorial (2 * k) : ℕ) : ℝ))) •
      powerSumForm f v p k

/-- The A-hat form (terms of exponent 7 and more vanish for degree reasons). -/
def ahatForm (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) : Gr :=
  ∑ n ∈ Finset.range 7,
    (1 / ((Nat.factorial n : ℕ) : ℝ)) • logAhatForm f v p ^ n

/-- The Chern character form of the complexified tangent bundle. -/
def chForm (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) : Gr :=
  algebraMap ℝ Gr 24 + ∑ k ∈ Finset.Icc 1 6,
    (2 / ((Nat.factorial (2 * k) : ℕ) : ℝ)) • powerSumForm f v p k

/-- 24-dimensional area in Euclidean space: Hausdorff measure, normalized to agree
with Lebesgue measure on 24-dimensional Euclidean space. -/
def area24 (N : ℕ) : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N)) :=
  (MeasureTheory.volume (Metric.closedBall (0 : E24) 1) /
    MeasureTheory.Measure.hausdorffMeasure (24 : ℝ) (Metric.closedBall (0 : E24) 1)) •
    MeasureTheory.Measure.hausdorffMeasure (24 : ℝ)

/-- Integral over `M` of the top degree component of a form written in the frame. -/
def integrateForm (f : M → EuclideanSpace ℝ (Fin N)) (ω : M → Gr) : ℝ :=
  letI : MeasurableSpace M := borel M
  ∫ p, topCoeff (ω p) ∂(MeasureTheory.Measure.comap f (area24 N))

/-- The A-hat genus. -/
def ahatGenus (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) : ℝ :=
  integrateForm f (fun p => ahatForm f v p)

/-- The A-hat genus twisted by the complexified tangent bundle. -/
def ahatGenusTwisted (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p) : ℝ :=
  integrateForm f (fun p => ahatForm f v p * chForm f v p)

end Genera

/-- There is a connected closed smooth 24-dimensional string manifold with A-hat genus 1 and
vanishing A-hat genus twisted by the tangent bundle (computed with an embedding in Euclidean
space and an orientation), with a faithful action of the Monster by diffeomorphisms. -/
def Hypothesis : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
      (v : (p : M) → Fin 24 → TangentSpace I24 p),
      ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Injective f ∧
      IsOrientedFrame f v ∧
      ahatGenus f v = 1 ∧
      ahatGenusTwisted f v = 0) ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      IsMonster G ∧ FaithfulSMul G M ∧
      ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)

-- @@ Stmt
/-- A closed connected string 24-manifold with the two prescribed genera, on which the Monster
acts smoothly with a dense open set of regular orbits, and such that equivariant smooth maps
to any real representation can be prescribed at finitely many free points of distinct orbits. -/
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
      (v : (p : M) → Fin 24 → TangentSpace I24 p),
      ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Injective f ∧
      IsOrientedFrame f v ∧
      ahatGenus f v = 1 ∧
      ahatGenusTwisted f v = 0) ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      IsMonster G ∧
      (∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) ∧
      (∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
        Function.Injective (fun g : G => g • p) ∧
        Nat.card (MulAction.orbit G p) = monsterOrder) ∧
      ∀ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
        (ρ : G →* Module.End ℝ V) (P : Finset M) (w : M → V),
        (∀ p ∈ P, ∀ q ∈ P, ∀ g : G, g • p = q → g = 1) →
        ∃ Φ : M → V,
          ContMDiff I24 (modelWithCornersSelf ℝ V) ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
          (∀ (g : G) (q : M), Φ (g • q) = ρ g (Φ q)) ∧
          ∀ p ∈ P, Φ p = w p

-- @@ Proof
lemma one_le_inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  first
  | exact WithTop.coe_le_coe.2 le_top
  | exact_mod_cast le_top
  | simp

lemma hat_contDiffOn {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] [IsManifold I24 1 M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : M → F)
    (hu : ContMDiff I24 (modelWithCornersSelf ℝ F) 1 u) (p : M) :
    ContDiffOn ℝ 1 (fun x : E24 => u ((chartAt E24 p).symm x)) (chartAt E24 p).target := by
  have h1 : ContMDiffOn I24 I24 1 (chartAt E24 p).symm (chartAt E24 p).target :=
    contMDiffOn_chart_symm
  have h2 : ContMDiffOn I24 (modelWithCornersSelf ℝ F) 1
      (fun x : E24 => u ((chartAt E24 p).symm x)) (chartAt E24 p).target :=
    hu.comp_contMDiffOn h1
  exact contMDiffOn_iff_contDiffOn.1 h2

lemma hat_contDiffAt {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] [IsManifold I24 1 M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : M → F)
    (hu : ContMDiff I24 (modelWithCornersSelf ℝ F) 1 u) (p : M) :
    ContDiffAt ℝ 1 (fun x : E24 => u ((chartAt E24 p).symm x)) (chartAt E24 p p) :=
  (hat_contDiffOn u hu p).contDiffAt
    ((chartAt E24 p).open_target.mem_nhds ((chartAt E24 p).map_source (mem_chart_source E24 p)))

lemma hat_strict {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] [IsManifold I24 1 M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : M → F)
    (hu : ContMDiff I24 (modelWithCornersSelf ℝ F) 1 u) (p : M) :
    HasStrictFDerivAt (fun x : E24 => u ((chartAt E24 p).symm x))
      (fderiv ℝ (fun x : E24 => u ((chartAt E24 p).symm x)) (chartAt E24 p p))
      (chartAt E24 p p) := by
  have h := hat_contDiffAt u hu p
  have hd : DifferentiableAt ℝ (fun x : E24 => u ((chartAt E24 p).symm x))
      (chartAt E24 p p) := by
    first
    | exact h.differentiableAt one_ne_zero
    | exact h.differentiableAt le_rfl
  first
  | exact h.hasStrictFDerivAt hd.hasFDerivAt one_ne_zero
  | exact h.hasStrictFDerivAt' hd.hasFDerivAt one_ne_zero
  | exact h.hasStrictFDerivAt one_ne_zero
  | exact h.hasStrictFDerivAt hd.hasFDerivAt le_rfl
  | exact h.hasStrictFDerivAt' hd.hasFDerivAt le_rfl
  | exact h.hasStrictFDerivAt le_rfl

lemma hat_cont {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] [IsManifold I24 1 M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : M → F)
    (hu : ContMDiff I24 (modelWithCornersSelf ℝ F) 1 u) (p : M) :
    Filter.Tendsto
      (fun q : M => fderiv ℝ (fun x : E24 => u ((chartAt E24 p).symm x)) (chartAt E24 p q))
      (nhds p)
      (nhds (fderiv ℝ (fun x : E24 => u ((chartAt E24 p).symm x)) (chartAt E24 p p))) := by
  have h1 : ContinuousAt (fderiv ℝ (fun x : E24 => u ((chartAt E24 p).symm x)))
      (chartAt E24 p p) :=
    ((hat_contDiffAt u hu p).fderiv_right (m := 0) (by simp)).continuousAt
  have h2 : Filter.Tendsto (fun q : M => chartAt E24 p q) (nhds p)
      (nhds (chartAt E24 p p)) :=
    (chartAt E24 p).continuousAt (mem_chart_source E24 p)
  exact Filter.Tendsto.comp h1 h2

lemma imm {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N)) (v : (p : M) → Fin 24 → TangentSpace I24 p)
    (hf : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) 1 f)
    (hv : IsOrientedFrame f v) (p : M) :
    LinearMap.ker ((fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p) :
      E24 →L[ℝ] EuclideanSpace ℝ (Fin N)) : E24 →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) = ⊥ := by
  have hm : MDifferentiableAt I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) f p :=
    (hf p).mdifferentiableAt (by first | exact one_ne_zero | exact le_rfl)
  have hun : Set.range I24 = Set.univ := by
    first
    | exact I24.range_eq_univ
    | simp
  have hr : fderivWithin ℝ
      (writtenInExtChartAt I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) p f)
      (Set.range I24) (extChartAt I24 p p) =
      fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p) := by
    rw [hun, fderivWithin_univ] <;> rfl
  generalize hD : fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p) = D
  rw [hD] at hr
  have hpush : ∀ i, push f v p i = D (v p i) := by
    intro i
    have h := DFunLike.congr_fun hm.mfderiv (v p i)
    exact h.trans (DFunLike.congr_fun hr (v p i))
  have hli : LinearIndependent ℝ (push f v p) := (hv.orthonormal p).linearIndependent
  have hle : Submodule.span ℝ (Set.range (push f v p)) ≤
      LinearMap.range (D : E24 →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨v p i, (hpush i).symm⟩
  have h24 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h24
  have hmono := Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (D : E24 →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
  have hE : Module.finrank ℝ E24 = 24 := by simp
  have hk : Module.finrank ℝ
      (LinearMap.ker (D : E24 →ₗ[ℝ] EuclideanSpace ℝ (Fin N))) = 0 := by
    first
    | omega
    | (rw [hE] at hrn; omega)
  exact Submodule.finrank_eq_zero.1 hk

lemma locInj {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : E24 → F)
    (D : E24 →L[ℝ] F) (x0 : E24) (hs : HasStrictFDerivAt w D x0)
    (hk : LinearMap.ker (D : E24 →ₗ[ℝ] F) = ⊥) :
    ∀ᶠ z : E24 × E24 in nhds (x0, x0), w z.1 = w z.2 → z.1 = z.2 := by
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith (D : E24 →ₗ[ℝ] F) hk
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have ho : Asymptotics.IsLittleO (nhds (x0, x0))
      (fun z : E24 × E24 => w z.1 - w z.2 - D (z.1 - z.2))
      (fun z : E24 × E24 => z.1 - z.2) := by
    first
    | exact hs.isLittleO
    | exact hasStrictFDerivAt_iff_isLittleO.1 hs
  have hc : (0 : ℝ) < (2 * (K : ℝ))⁻¹ := by positivity
  have h := Asymptotics.isLittleO_iff.1 ho hc
  filter_upwards [h] with z hz hw
  have hz' : ‖w z.1 - w z.2 - D (z.1 - z.2)‖ ≤ (2 * (K : ℝ))⁻¹ * ‖z.1 - z.2‖ := hz
  rw [hw, sub_self, zero_sub, norm_neg] at hz'
  have h1 : ‖z.1 - z.2‖ ≤ (K : ℝ) * ‖D (z.1 - z.2)‖ := by
    have h0 := hA.le_mul_dist z.1 z.2
    rw [dist_eq_norm, dist_eq_norm] at h0
    rw [map_sub]
    exact h0
  have h2 := mul_le_mul_of_nonneg_left hz' hK'.le
  have h3 : (K : ℝ) * ((2 * (K : ℝ))⁻¹ * ‖z.1 - z.2‖) = ‖z.1 - z.2‖ / 2 := by
    have hne : (K : ℝ) ≠ 0 := hK'.ne'
    rw [← mul_assoc, mul_inv, mul_comm (2 : ℝ)⁻¹ _, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    ring
  have h4 : ‖z.1 - z.2‖ ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

lemma strict_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : ℕ → E24 → F)
    (D : E24 →L[ℝ] F) (x0 : E24) (hs : ∀ k, HasStrictFDerivAt (w k) D x0) (n : ℕ) :
    HasStrictFDerivAt (fun x => ∑ k ∈ Finset.range n, w k x) ((n : ℝ) • D) x0 := by
  induction n with
  | zero =>
    have e1 : (fun x => ∑ k ∈ Finset.range 0, w k x) = fun _ => (0 : F) :=
      funext fun x => Finset.sum_range_zero _
    rw [e1, Nat.cast_zero, zero_smul]
    first
    | exact hasStrictFDerivAt_const _ _
    | simp
  | succ n ih =>
    have h2 : HasStrictFDerivAt (fun x => (∑ k ∈ Finset.range n, w k x) + w n x)
        ((n : ℝ) • D + D) x0 := ih.add (hs n)
    have e1 : (fun x => ∑ k ∈ Finset.range (n + 1), w k x) =
        fun x => (∑ k ∈ Finset.range n, w k x) + w n x :=
      funext fun x => Finset.sum_range_succ (fun k => w k x) n
    have e2 : (((n + 1 : ℕ) : ℝ)) • D = (n : ℝ) • D + D := by
      rw [Nat.cast_succ, add_smul, one_smul]
    rw [e1, e2]
    exact h2

lemma pow_fix {M G : Type} [Group G] [MulAction G M] (g : G) (q : M) (h : g • q = q) (k : ℕ) :
    g ^ k • q = q := by
  induction k with
  | zero => rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ, mul_smul, h, ih]

lemma fix_closed {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] [IsManifold I24 1 M]
    [T2Space M] {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N))
    (hf : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) 1 f)
    (himm : ∀ p : M, LinearMap.ker
      ((fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p) :
      E24 →L[ℝ] EuclideanSpace ℝ (Fin N)) : E24 →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) = ⊥)
    {G : Type} [Group G] [Finite G] [MulAction G M]
    (hs : ∀ g : G, ContMDiff I24 I24 1 (fun p : M => g • p)) (g : G) :
    IsClosed (interior {q : M | g • q = q}) := by
  have hc : ∀ x : G, Continuous (fun q : M => x • q) := fun x => (hs x).continuous
  refine isClosed_of_closure_subset fun p hp => ?_
  have hFix : IsClosed {q : M | g • q = q} := isClosed_eq (hc g) continuous_id
  have hgp : g • p = p := (hFix.closure_subset_iff.2 interior_subset) hp
  have hsrc : p ∈ (chartAt E24 p).source := mem_chart_source E24 p
  have hu : ∀ k : ℕ, ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) 1
      (fun q : M => f (g ^ k • q)) := fun k => hf.comp (hs (g ^ k))
  have hfreq : ∃ᶠ q in nhds p, q ∈ interior {q : M | g • q = q} :=
    mem_closure_iff_frequently.1 hp
  have hD : ∀ k : ℕ,
      fderiv ℝ (fun x : E24 => f (g ^ k • (chartAt E24 p).symm x)) (chartAt E24 p p) =
      fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p) := by
    intro k
    by_contra hne
    have hne' : fderiv ℝ (fun x : E24 => f (g ^ k • (chartAt E24 p).symm x))
          (chartAt E24 p p) -
        fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p) ≠ 0 :=
      sub_ne_zero.2 hne
    have hsub := Filter.Tendsto.sub
      (hat_cont (fun q : M => f (g ^ k • q)) (hu k) p) (hat_cont f hf p)
    have hev := Filter.Tendsto.eventually_ne hsub hne'
    have hsev : ∀ᶠ q in nhds p, q ∈ (chartAt E24 p).source :=
      (chartAt E24 p).open_source.mem_nhds hsrc
    obtain ⟨q, hqS, hqne, hqs⟩ := (hfreq.and_eventually (hev.and hsev)).exists
    have hnb : interior {q : M | g • q = q} ∈
        nhds ((chartAt E24 p).symm (chartAt E24 p q)) := by
      rw [(chartAt E24 p).left_inv hqs]
      exact isOpen_interior.mem_nhds hqS
    have hmem := ((chartAt E24 p).continuousAt_symm
      ((chartAt E24 p).map_source hqs)).preimage_mem_nhds hnb
    have heq : (fun x : E24 => f (g ^ k • (chartAt E24 p).symm x)) =ᶠ[nhds (chartAt E24 p q)]
        (fun x : E24 => f ((chartAt E24 p).symm x)) := by
      filter_upwards [hmem] with x hx
      have hx1 : (chartAt E24 p).symm x ∈ interior {q : M | g • q = q} := hx
      have hx2 : (chartAt E24 p).symm x ∈ {q : M | g • q = q} := interior_subset hx1
      have hx' : g • (chartAt E24 p).symm x = (chartAt E24 p).symm x := hx2
      show f (g ^ k • (chartAt E24 p).symm x) = f ((chartAt E24 p).symm x)
      rw [pow_fix g _ hx' k]
    have hfd : fderiv ℝ (fun x : E24 => f (g ^ k • (chartAt E24 p).symm x))
          (chartAt E24 p q) =
        fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p q) :=
      heq.fderiv_eq
    have hfd0 : fderiv ℝ (fun x : E24 => f (g ^ k • (chartAt E24 p).symm x))
          (chartAt E24 p q) -
        fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p q) = 0 :=
      sub_eq_zero.2 hfd
    exact hqne hfd0
  have hst : ∀ k : ℕ, HasStrictFDerivAt
      (fun x : E24 => f (g ^ k • (chartAt E24 p).symm x))
      (fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p))
      (chartAt E24 p p) := by
    intro k
    have h := hat_strict (fun q : M => f (g ^ k • q)) (hu k) p
    rw [← hD k]
    exact h
  have hsum := strict_sum (fun k (x : E24) => f (g ^ k • (chartAt E24 p).symm x)) _ _ hst
    (orderOf g)
  have hn : ((orderOf g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (orderOf_pos g).ne'
  have hker : LinearMap.ker ((((orderOf g : ℕ) : ℝ) •
      (fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p)) :
      E24 →L[ℝ] EuclideanSpace ℝ (Fin N)) : E24 →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun m hm => ?_
    refine LinearMap.ker_eq_bot'.1 (himm p) m ?_
    have h0 : ((orderOf g : ℕ) : ℝ) •
      (fderiv ℝ (fun x : E24 => f ((chartAt E24 p).symm x)) (chartAt E24 p p)) m = 0 := hm
    exact (smul_eq_zero.1 h0).resolve_left hn
  have hinj := locInj _ _ _ hsum hker
  have t1 : Filter.Tendsto (fun q : M => chartAt E24 p q) (nhds p)
      (nhds (chartAt E24 p p)) := (chartAt E24 p).continuousAt hsrc
  have t2 : Filter.Tendsto (fun q : M => g • q) (nhds p) (nhds p) := by
    have t0 : Filter.Tendsto (fun q : M => g • q) (nhds p) (nhds (g • p)) := (hc g).tendsto p
    rw [hgp] at t0
    exact t0
  have t3 : Filter.Tendsto (fun q : M => chartAt E24 p (g • q)) (nhds p)
      (nhds (chartAt E24 p p)) := t1.comp t2
  have t4 : Filter.Tendsto (fun q : M => (chartAt E24 p (g • q), chartAt E24 p q)) (nhds p)
      (nhds (chartAt E24 p p, chartAt E24 p p)) := t3.prodMk_nhds t1
  have ev1 := t4.eventually hinj
  have ev2 : ∀ᶠ q in nhds p, q ∈ (chartAt E24 p).source :=
    (chartAt E24 p).open_source.mem_nhds hsrc
  have ev3 : ∀ᶠ q in nhds p, g • q ∈ (chartAt E24 p).source := t2.eventually ev2
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [ev1, ev2, ev3] with q h1 h2 h3
  have key : (∑ k ∈ Finset.range (orderOf g), f (g ^ k • g • q)) =
      ∑ k ∈ Finset.range (orderOf g), f (g ^ k • q) := by
    have s1 := Finset.sum_range_succ (fun k => f (g ^ k • q)) (orderOf g)
    have s2 := Finset.sum_range_succ' (fun k => f (g ^ k • q)) (orderOf g)
    have s3 : f (g ^ orderOf g • q) = f (g ^ 0 • q) := by
      rw [pow_orderOf_eq_one, pow_zero]
    have s4 : (∑ k ∈ Finset.range (orderOf g), f (g ^ k • g • q)) =
        ∑ k ∈ Finset.range (orderOf g), f (g ^ (k + 1) • q) :=
      Finset.sum_congr rfl fun k _ => by rw [pow_succ, mul_smul]
    have s5 : (∑ k ∈ Finset.range (orderOf g), f (g ^ (k + 1) • q)) + f (g ^ 0 • q) =
        (∑ k ∈ Finset.range (orderOf g), f (g ^ k • q)) + f (g ^ 0 • q) := by
      refine s2.symm.trans (s1.trans ?_)
      exact congrArg (fun y => (∑ k ∈ Finset.range (orderOf g), f (g ^ k • q)) + y) s3
    exact s4.trans (add_right_cancel s5)
  have h4 : chartAt E24 p (g • q) = chartAt E24 p q := by
    apply h1
    show (∑ k ∈ Finset.range (orderOf g),
        f (g ^ k • (chartAt E24 p).symm (chartAt E24 p (g • q)))) =
      ∑ k ∈ Finset.range (orderOf g), f (g ^ k • (chartAt E24 p).symm (chartAt E24 p q))
    rw [(chartAt E24 p).left_inv h3, (chartAt E24 p).left_inv h2]
    exact key
  exact (chartAt E24 p).injOn h3 h2 h4

lemma free_dense {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {G : Type} [Group G] [Finite G] [MulAction G M] [FaithfulSMul G M]
    (hc : ∀ x : G, Continuous (fun q : M => x • q))
    (hcl : ∀ g : G, IsClosed (interior {q : M | g • q = q})) :
    ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U, Function.Injective (fun g : G => g • p) := by
  have hopen : ∀ s : {g : G // g ≠ 1}, IsOpen ({q : M | s.1 • q = q}ᶜ) := fun s =>
    (isClosed_eq (hc s.1) continuous_id).isOpen_compl
  have hdense : ∀ s : {g : G // g ≠ 1}, Dense ({q : M | s.1 • q = q}ᶜ) := by
    intro s
    refine interior_eq_empty_iff_dense_compl.1 ?_
    have hclopen : IsClopen (interior {q : M | s.1 • q = q}) := ⟨hcl s.1, isOpen_interior⟩
    rcases isClopen_iff.1 hclopen with h | h
    · exact h
    · exfalso
      apply s.2
      have hall : ∀ q : M, s.1 • q = (1 : G) • q := by
        intro q
        rw [one_smul]
        have hq : q ∈ interior {q : M | s.1 • q = q} := by
          rw [h]
          exact Set.mem_univ q
        exact interior_subset hq
      exact FaithfulSMul.eq_of_smul_eq_smul hall
  refine ⟨⋂ s : {g : G // g ≠ 1}, {q : M | s.1 • q = q}ᶜ,
    isOpen_iInter_of_finite hopen, dense_iInter_of_isOpen hopen hdense, ?_⟩
  intro p hp g h hgh
  have h' : g • p = h • p := hgh
  by_contra hne
  have hne' : h⁻¹ * g ≠ 1 := fun h1 => hne (inv_mul_eq_one.1 h1).symm
  have hmem := Set.mem_iInter.1 hp ⟨h⁻¹ * g, hne'⟩
  apply hmem
  show (h⁻¹ * g) • p = p
  rw [mul_smul, h', inv_smul_smul]

lemma exists_lagr {M : Type} {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N))
    (hf : Function.Injective f) (T : Finset M) (p : M) :
    ∃ U : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) U ∧
      U (f p) = 1 ∧ ∀ t ∈ T, t ≠ p → U (f t) = 0 := by
  classical
  refine ⟨fun y => ∏ t ∈ T.erase p, ((‖f p - f t‖ ^ 2)⁻¹ * ‖y - f t‖ ^ 2), ?_, ?_, ?_⟩
  · refine contDiff_prod fun t _ => ?_
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  · refine Finset.prod_eq_one fun t ht => ?_
    have hne : t ≠ p := (Finset.mem_erase.1 ht).1
    have h1 : f p - f t ≠ 0 := sub_ne_zero.2 fun h => hne (hf h).symm
    exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h1))
  · intro t ht hne
    refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, ht⟩) ?_
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]

lemma interpolate {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N))
    (hf : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfi : Function.Injective f)
    {G : Type} [Group G] [Finite G] [MulAction G M]
    (hs : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p))
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : G →* Module.End ℝ V) (P : Finset M) (w : M → V)
    (hP : ∀ p ∈ P, ∀ q ∈ P, ∀ g : G, g • p = q → g = 1) :
    ∃ Φ : M → V,
      ContMDiff I24 (modelWithCornersSelf ℝ V) ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
      (∀ (g : G) (q : M), Φ (g • q) = ρ g (Φ q)) ∧
      ∀ p ∈ P, Φ p = w p := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨T, hT⟩ : ∃ T : Finset M, ∀ p ∈ P, ∀ g : G, g • p ∈ T := by
    refine ⟨P.biUnion fun p => (Finset.univ : Finset G).image fun g => g • p, ?_⟩
    intro p hp g
    exact Finset.mem_biUnion.2
      ⟨p, hp, Finset.mem_image.2 ⟨g, Finset.mem_univ g, rfl⟩⟩
  choose U hU hU1 hU0 using fun p => exists_lagr f hfi T p
  refine ⟨fun q => ∑ p ∈ P, ∑ g : G, U p (f (g⁻¹ • q)) • ρ g (w p), ?_, ?_, ?_⟩
  · have hY : ContMDiff I24 (modelWithCornersSelf ℝ (G → EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (q : M) (g : G) => f (g⁻¹ • q)) :=
      contMDiff_pi_space.2 fun g => hf.comp (hs g⁻¹)
    have hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : G → EuclideanSpace ℝ (Fin N) =>
          ∑ p ∈ P, ∑ g : G, U p (y g) • ρ g (w p)) := by
      refine ContDiff.sum fun p _ => ContDiff.sum fun g _ => ?_
      have ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : G → EuclideanSpace ℝ (Fin N) => y g) := by
        first
        | exact contDiff_apply ℝ (EuclideanSpace ℝ (Fin N)) g
        | fun_prop
      have hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : G → EuclideanSpace ℝ (Fin N) => U p (y g)) := (hU p).comp ha
      exact hb.smul contDiff_const
    exact hΨ.contMDiff.comp hY
  · intro h q
    show (∑ p ∈ P, ∑ g : G, U p (f (g⁻¹ • h • q)) • ρ g (w p)) =
      ρ h (∑ p ∈ P, ∑ g : G, U p (f (g⁻¹ • q)) • ρ g (w p))
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft h)
      (fun g : G => U p (f (g⁻¹ • h • q)) • ρ g (w p))).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    have e1 : (h * g)⁻¹ • h • q = g⁻¹ • q := by
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
    show U p (f ((h * g)⁻¹ • h • q)) • ρ (h * g) (w p) =
      ρ h (U p (f (g⁻¹ • q)) • ρ g (w p))
    rw [e1, map_mul ρ h g, Module.End.mul_apply, map_smul]
  · intro p' hp'
    have key : ∀ p ∈ P, ∀ g : G, ¬ (p = p' ∧ g = 1) → U p (f (g⁻¹ • p')) = 0 := by
      intro p hp g hng
      refine hU0 p _ (hT p' hp' g⁻¹) fun heq => hng ?_
      have hg1 : g⁻¹ = 1 := hP p' hp' p hp g⁻¹ heq
      refine ⟨?_, inv_eq_one.1 hg1⟩
      rw [hg1, one_smul] at heq
      exact heq.symm
    show (∑ p ∈ P, ∑ g : G, U p (f (g⁻¹ • p')) • ρ g (w p)) = w p'
    refine (Finset.sum_eq_single_of_mem p' hp' (fun p hp hne =>
      Finset.sum_eq_zero fun g _ => by
        rw [key p hp g (fun h => hne h.1), zero_smul])).trans ?_
    refine (Fintype.sum_eq_single (1 : G) (fun g hg => by
        rw [key p' hp' g (fun h => hg h.2), zero_smul])).trans ?_
    show U p' (f ((1 : G)⁻¹ • p')) • ρ 1 (w p') = w p'
    rw [inv_one, one_smul G p', hU1 p', one_smul, map_one, Module.End.one_apply]

theorem main : Hypothesis → Result := by
  rintro ⟨M, i1, i2, i3, i4, i5, i6, i7, hstr, ⟨N, f, v, hf, hfi, hv, h1, h2⟩,
    G, j1, j2, hG, hfaith, hs⟩
  haveI : Finite G := hG.1
  haveI : FaithfulSMul G M := hfaith
  have hf1 : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) 1 f :=
    hf.of_le one_le_inf
  have hs1 : ∀ g : G, ContMDiff I24 I24 1 (fun p : M => g • p) :=
    fun g => (hs g).of_le one_le_inf
  refine ⟨M, i1, i2, i3, i4, i5, i6, i7, hstr, ⟨N, f, v, hf, hfi, hv, h1, h2⟩,
    G, j1, j2, hG, hs, ?_, ?_⟩
  · obtain ⟨U, hUo, hUd, hU⟩ := free_dense (M := M) (G := G)
      (fun x => (hs1 x).continuous)
      (fun g => fix_closed f hf1 (fun p => imm f v hf1 hv p) hs1 g)
    refine ⟨U, hUo, hUd, fun p hp => ⟨hU p hp, ?_⟩⟩
    have hcard : Nat.card (Set.range (fun g : G => g • p)) = Nat.card G :=
      Nat.card_congr (Equiv.ofInjective (fun g : G => g • p) (hU p hp)).symm
    exact hcard.trans hG.2.2
  · intro V k1 k2 ρ P w hP
    exact interpolate f hf hfi hs V ρ P w hP

theorem reverse : Result → Hypothesis := by
  rintro ⟨M, i1, i2, i3, i4, i5, i6, i7, hstr, hgen, G, j1, j2, hG, hs,
    ⟨U, _, hUd, hU⟩, _⟩
  haveI : Nonempty M := ConnectedSpace.toNonempty
  obtain ⟨p, hp⟩ := hUd.nonempty
  refine ⟨M, i1, i2, i3, i4, i5, i6, i7, hstr, hgen, G, j1, j2, hG, ?_, hs⟩
  exact ⟨fun h => (hU p hp).1 (h p)⟩
