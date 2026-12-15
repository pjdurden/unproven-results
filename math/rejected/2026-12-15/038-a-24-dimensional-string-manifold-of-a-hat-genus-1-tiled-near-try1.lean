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
/-- The translates of `W` by the elements of `G` are pairwise disjoint. -/
def IsTile (G : Type) [Group G] {M : Type} [MulAction G M] (W : Set M) : Prop :=
  ∀ g h : G, g ≠ h → Disjoint ((fun x : M => g • x) '' W) ((fun x : M => h • x) '' W)

/-- There is a closed connected smooth string 24-manifold with A-hat genus 1 and vanishing
twisted genus, with a smooth Monster action, such that on a dense open set every orbit has
exactly as many points as the Monster has elements and every point has a neighbourhood with
pairwise disjoint translates, while every orbit in the manifold is a single point or has at
least 71 points. -/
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
        Nat.card (MulAction.orbit G p) = monsterOrder ∧
        ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ IsTile G W) ∧
      (∀ p : M, (∀ g : G, g • p = p) ∨ 71 ≤ Nat.card (MulAction.orbit G p))

-- @@ Proof
open scoped Filter Topology

theorem one_le_smooth : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)

theorem sum_shift {V : Type} [AddCommGroup V] (u : ℕ → V) (n : ℕ) (h : u n = u 0) :
    ∑ i ∈ Finset.range n, u (i + 1) = ∑ i ∈ Finset.range n, u i := by
  have a := Finset.sum_range_succ u n
  have b := Finset.sum_range_succ' u n
  rw [h] at a
  exact add_right_cancel (b.symm.trans a)

/-- A linear map sending some 24 vectors to independent vectors has a left inverse. -/
theorem exists_retraction {N : ℕ} (A : E24 →L[ℝ] EuclideanSpace ℝ (Fin N))
    (w : Fin 24 → E24) (h : LinearIndependent ℝ (fun i => A (w i))) :
    ∃ L : EuclideanSpace ℝ (Fin N) →L[ℝ] E24,
      L.comp A = ContinuousLinearMap.id ℝ E24 := by
  have hker : LinearMap.ker A.toLinearMap = ⊥ := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => A (w i))) = 24 :=
      (finrank_span_eq_card h).trans (Fintype.card_fin 24)
    have h2 : Submodule.span ℝ (Set.range fun i => A (w i)) ≤
        LinearMap.range A.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨w i, rfl⟩
    have h3 := Submodule.finrank_mono h2
    have h4 := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    have h5 : Module.finrank ℝ E24 = 24 := finrank_euclideanSpace_fin
    have h6 : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = 0 := by
      rw [h1] at h3
      rw [h5] at h4
      omega
    exact Submodule.finrank_eq_zero.mp h6
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective A.toLinearMap hker
  refine ⟨LinearMap.toContinuousLinearMap L, ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : L (A x) = x := LinearMap.congr_fun hL x
  exact hx

/-- Inverse function theorem in the form used below. -/
theorem local_retract {N : ℕ} (H F : E24 → EuclideanSpace ℝ (Fin N)) (a : E24) (c : ℝ)
    (hc : c ≠ 0) (hH : ContDiffAt ℝ 1 H a) (hd : fderiv ℝ H a = c • fderiv ℝ F a)
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] E24)
    (hL : L.comp (fderiv ℝ F a) = ContinuousLinearMap.id ℝ E24) :
    ∃ φ : EuclideanSpace ℝ (Fin N) → E24, ∀ᶠ y in nhds a, φ (H y) = y := by
  have hdiff : DifferentiableAt ℝ H a := hH.differentiableAt one_ne_zero
  have h0 : HasFDerivAt H (fderiv ℝ H a) a := hdiff.hasFDerivAt
  have h1 : HasStrictFDerivAt H (fderiv ℝ H a) a := by
    first
      | exact hH.hasStrictFDerivAt h0 one_ne_zero
      | exact hH.hasStrictFDerivAt' h0 one_ne_zero
      | exact hH.hasStrictFDerivAt one_ne_zero
  have h2 : HasStrictFDerivAt (fun x => (c⁻¹ • L) (H x))
      ((c⁻¹ • L).comp (fderiv ℝ H a)) a := by
    first
      | exact (c⁻¹ • L).hasStrictFDerivAt.comp a h1
      | exact HasStrictFDerivAt.comp a (c⁻¹ • L).hasStrictFDerivAt h1
      | exact (c⁻¹ • L).hasStrictFDerivAt.comp h1
  have h3 : (c⁻¹ • L).comp (fderiv ℝ H a) =
      ((ContinuousLinearEquiv.refl ℝ E24 : E24 ≃L[ℝ] E24) : E24 →L[ℝ] E24) := by
    rw [hd]
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : L (fderiv ℝ F a x) = x := DFunLike.congr_fun hL x
    have hm : L (c • fderiv ℝ F a x) = c • L (fderiv ℝ F a x) := by
      first
        | exact map_smul L c _
        | simp
    show c⁻¹ • L (c • fderiv ℝ F a x) = x
    rw [hm, hx, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h3] at h2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E24 → E24, ∀ᶠ x in nhds a, ψ ((c⁻¹ • L) (H x)) = x := by
    first
      | exact ⟨_, h2.eventually_left_inverse⟩
      | exact ⟨h2.localInverse _ _ _, h2.eventually_left_inverse⟩
  exact ⟨fun y => ψ ((c⁻¹ • L) y), hψ⟩

theorem chart_smooth {M : Type} [TopologicalSpace M] [ChartedSpace E24 M]
    [IsManifold I24 1 M] {N : ℕ} (u : M → EuclideanSpace ℝ (Fin N))
    (hu : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) u) (p : M) :
    ContDiffOn ℝ 1 (fun y : E24 => u ((extChartAt I24 p).symm y))
      (extChartAt I24 p).target := by
  have h1 : ContMDiffOn (modelWithCornersSelf ℝ E24) I24 1 (extChartAt I24 p).symm
      (extChartAt I24 p).target := contMDiffOn_extChartAt_symm p
  have h2 : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) 1 u :=
    hu.of_le one_le_smooth
  exact contMDiffOn_iff_contDiffOn.mp (h2.comp_contMDiffOn h1)

theorem push_eq {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N))
    (hf : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (p : M) → Fin 24 → TangentSpace I24 p) (p : M) (i : Fin 24) :
    push f v p i =
      fderiv ℝ (fun y : E24 => f ((extChartAt I24 p).symm y)) (extChartAt I24 p p)
        (v p i) := by
  have hf1 : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) 1 f :=
    hf.of_le one_le_smooth
  have h : MDifferentiableAt I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) f p :=
    (hf1 p).mdifferentiableAt (by first | exact one_ne_zero | exact le_rfl)
  have h2 : mfderiv I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) f p =
      fderivWithin ℝ (writtenInExtChartAt I24
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) p f)
        (Set.range I24) (extChartAt I24 p p) := h.mfderiv
  have hr : Set.range I24 = Set.univ := by
    first
      | exact ModelWithCorners.range_eq_univ I24
      | simp
  have hw : writtenInExtChartAt I24
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) p f =
      fun y : E24 => f ((extChartAt I24 p).symm y) := by
    first
      | rfl
      | (funext y; simp [writtenInExtChartAt])
  have h3 : fderivWithin ℝ (writtenInExtChartAt I24
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) p f)
        (Set.range I24) (extChartAt I24 p p) =
      fderiv ℝ (fun y : E24 => f ((extChartAt I24 p).symm y)) (extChartAt I24 p p) := by
    rw [hr, hw, fderivWithin_univ]
  have h4 := h2.trans h3
  exact congrArg (fun T : E24 →L[ℝ] EuclideanSpace ℝ (Fin N) => T (v p i)) h4

set_option maxHeartbeats 1000000 in
/-- The interior of the fixed set of a smooth symmetry of finite order is closed. -/
theorem fix_step {M : Type} [TopologicalSpace M] [ChartedSpace E24 M]
    [IsManifold I24 1 M] [T2Space M] {G : Type} [Group G] [MulAction G M] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p)
    (hf : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hv : ∀ p, Orthonormal ℝ (push f v p))
    (hs : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p))
    (g : G) (n : ℕ) (hn : 0 < n) (hgn : g ^ n = 1) (p : M)
    (hp : p ∈ closure (interior {x : M | g • x = x})) :
    p ∈ interior {x : M | g • x = x} := by
  have hcg : Continuous (fun x : M => g • x) := (hs g).continuous
  have hcl : IsClosed {x : M | g • x = x} := isClosed_eq hcg continuous_id
  have hp0' : p ∈ {x : M | g • x = x} := closure_minimal interior_subset hcl hp
  have hp0 : g • p = p := hp0'
  have hTo : IsOpen (extChartAt I24 p).target := by
    first
      | exact isOpen_extChartAt_target p
      | (rw [extChartAt_target]; simpa using (chartAt E24 p).open_target)
  have hat : (extChartAt I24 p).target ∈ nhds (extChartAt I24 p p) :=
    hTo.mem_nhds (mem_extChartAt_target p)
  have hec : Filter.Tendsto (extChartAt I24 p) (nhds p) (nhds (extChartAt I24 p p)) :=
    continuousAt_extChartAt p
  have hsrc : ∀ᶠ x in nhds p, x ∈ (extChartAt I24 p).source :=
    extChartAt_source_mem_nhds p
  have hFc0 : ContDiffOn ℝ 1 (fun y : E24 => f ((extChartAt I24 p).symm y))
      (extChartAt I24 p).target := chart_smooth f hf p
  have hHc0 : ContDiffOn ℝ 1
      (fun y : E24 => ∑ i ∈ Finset.range n, f (g ^ i • (extChartAt I24 p).symm y))
      (extChartAt I24 p).target := by
    apply ContDiffOn.sum
    intro i _
    exact chart_smooth (fun x : M => f (g ^ i • x)) (hf.comp (hs (g ^ i))) p
  obtain ⟨F, hF⟩ : ∃ F : E24 → EuclideanSpace ℝ (Fin N),
      F = fun y : E24 => f ((extChartAt I24 p).symm y) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : E24 → EuclideanSpace ℝ (Fin N),
      H = fun y : E24 => ∑ i ∈ Finset.range n, f (g ^ i • (extChartAt I24 p).symm y) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : E24 → EuclideanSpace ℝ (Fin N),
      D = fun y : E24 => H y - (n : ℝ) • F y := ⟨_, rfl⟩
  have hFc : ContDiffOn ℝ 1 F (extChartAt I24 p).target := by
    rw [hF]; exact hFc0
  have hHc : ContDiffOn ℝ 1 H (extChartAt I24 p).target := by
    rw [hH]; exact hHc0
  have hDc : ContDiffOn ℝ 1 D (extChartAt I24 p).target := by
    rw [hD]; exact hHc.sub (hFc.const_smul (n : ℝ))
  have hDf : ContinuousOn (fderiv ℝ D) (extChartAt I24 p).target :=
    hDc.continuousOn_fderiv_of_isOpen hTo
      (by first | exact le_rfl | exact one_ne_zero)
  have hDz : fderiv ℝ D (extChartAt I24 p p) = 0 := by
    by_contra hne
    have h1 : ∀ᶠ y in nhds (extChartAt I24 p p), fderiv ℝ D y ≠ 0 :=
      (hDf.continuousAt hat).eventually_ne hne
    have h2 : ∀ᶠ x in nhds p, fderiv ℝ D (extChartAt I24 p x) ≠ 0 := hec.eventually h1
    obtain ⟨x, hxA, hx1, hx2⟩ :=
      ((mem_closure_iff_frequently.mp hp).and_eventually (h2.and hsrc)).exists
    have hcs : ContinuousAt (extChartAt I24 p).symm (extChartAt I24 p x) :=
      (continuousOn_extChartAt_symm p).continuousAt
        (hTo.mem_nhds ((extChartAt I24 p).map_source hx2))
    have hmem : interior {x : M | g • x = x} ∈
        nhds ((extChartAt I24 p).symm (extChartAt I24 p x)) := by
      rw [(extChartAt I24 p).left_inv hx2]
      exact isOpen_interior.mem_nhds hxA
    have hev : D =ᶠ[nhds (extChartAt I24 p x)] fun _ => 0 := by
      filter_upwards [hcs.preimage_mem_nhds hmem] with y hy
      have hy0 : (extChartAt I24 p).symm y ∈ {x : M | g • x = x} := interior_subset hy
      have hy1 : g • (extChartAt I24 p).symm y = (extChartAt I24 p).symm y := hy0
      have hpow : ∀ i : ℕ,
          g ^ i • (extChartAt I24 p).symm y = (extChartAt I24 p).symm y := by
        intro i
        induction i with
        | zero => rw [pow_zero, one_smul]
        | succ i ih => rw [pow_succ, mul_smul, hy1, ih]
      have hzero : D y = 0 := by
        rw [hD]
        show H y - (n : ℝ) • F y = 0
        rw [hH, hF]
        show ∑ i ∈ Finset.range n, f (g ^ i • (extChartAt I24 p).symm y) -
          (n : ℝ) • f ((extChartAt I24 p).symm y) = 0
        simp only [hpow, Finset.sum_const, Finset.card_range]
        rw [← Nat.cast_smul_eq_nsmul ℝ, sub_self]
      exact hzero
    exact hx1 (by rw [hev.fderiv_eq]; simp)
  have hHd : DifferentiableAt ℝ H (extChartAt I24 p p) :=
    (hHc.contDiffAt hat).differentiableAt
      (by first | exact le_rfl | exact one_ne_zero)
  have hFd : DifferentiableAt ℝ F (extChartAt I24 p p) :=
    (hFc.contDiffAt hat).differentiableAt
      (by first | exact le_rfl | exact one_ne_zero)
  have hDd : HasFDerivAt D (fderiv ℝ H (extChartAt I24 p p) -
      (n : ℝ) • fderiv ℝ F (extChartAt I24 p p)) (extChartAt I24 p p) := by
    rw [hD]
    exact hHd.hasFDerivAt.sub (hFd.hasFDerivAt.const_smul (n : ℝ))
  have hder : fderiv ℝ H (extChartAt I24 p p) =
      (n : ℝ) • fderiv ℝ F (extChartAt I24 p p) :=
    sub_eq_zero.mp (hDd.fderiv.symm.trans hDz)
  have hli : LinearIndependent ℝ
      (fun i => fderiv ℝ F (extChartAt I24 p p) (v p i)) := by
    have h := (hv p).linearIndependent
    have e : push f v p = fun i => fderiv ℝ F (extChartAt I24 p p) (v p i) := by
      funext i
      rw [hF]
      exact push_eq f hf v p i
    rw [e] at h
    exact h
  obtain ⟨L, hL⟩ := exists_retraction (fderiv ℝ F (extChartAt I24 p p)) (v p) hli
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨φ, hφ⟩ := local_retract H F (extChartAt I24 p p) (n : ℝ) hn0
    (hHc.contDiffAt hat) hder L hL
  have hφ' : ∀ᶠ x in nhds p, φ (H (extChartAt I24 p x)) = extChartAt I24 p x :=
    hec.eventually hφ
  have hE : ∀ᶠ x in nhds p, x ∈ (extChartAt I24 p).source ∧
      φ (∑ i ∈ Finset.range n, f (g ^ i • x)) = extChartAt I24 p x := by
    filter_upwards [hsrc, hφ'] with x hx1 hx2
    refine ⟨hx1, ?_⟩
    have h3 : H (extChartAt I24 p x) = ∑ i ∈ Finset.range n, f (g ^ i • x) := by
      rw [hH]
      show ∑ i ∈ Finset.range n,
        f (g ^ i • (extChartAt I24 p).symm (extChartAt I24 p x)) = _
      rw [(extChartAt I24 p).left_inv hx1]
    rw [← h3]
    exact hx2
  have ht : Filter.Tendsto (fun x : M => g • x) (nhds p) (nhds (g • p)) := hcg.tendsto p
  rw [hp0] at ht
  have hE2 : ∀ᶠ x in nhds p, g • x ∈ (extChartAt I24 p).source ∧
      φ (∑ i ∈ Finset.range n, f (g ^ i • g • x)) = extChartAt I24 p (g • x) :=
    ht.eventually hE
  have hinv : ∀ x : M, ∑ i ∈ Finset.range n, f (g ^ i • g • x) =
      ∑ i ∈ Finset.range n, f (g ^ i • x) := by
    intro x
    have hu := sum_shift (fun i => f (g ^ i • x)) n (by
      show f (g ^ n • x) = f (g ^ 0 • x)
      rw [hgn, pow_zero])
    calc ∑ i ∈ Finset.range n, f (g ^ i • g • x)
        = ∑ i ∈ Finset.range n, f (g ^ (i + 1) • x) :=
          Finset.sum_congr rfl fun i _ => by rw [pow_succ, mul_smul]
      _ = ∑ i ∈ Finset.range n, f (g ^ i • x) := hu
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hE, hE2] with x h1 h2
  have h3 : extChartAt I24 p (g • x) = extChartAt I24 p x :=
    h2.2.symm.trans ((congrArg φ (hinv x)).trans h1.2)
  exact (extChartAt I24 p).injOn h2.1 h1.1 h3

/-- A symmetry of finite order fixing a nonempty open set fixes everything. -/
theorem fix_all {M : Type} [TopologicalSpace M] [ChartedSpace E24 M]
    [IsManifold I24 1 M] [T2Space M] [ConnectedSpace M]
    {G : Type} [Group G] [MulAction G M] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p)
    (hf : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hv : ∀ p, Orthonormal ℝ (push f v p))
    (hs : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p))
    (g : G) (n : ℕ) (hn : 0 < n) (hgn : g ^ n = 1)
    (hne : (interior {x : M | g • x = x}).Nonempty) : ∀ x : M, g • x = x := by
  have hcl : IsClosed (interior {x : M | g • x = x}) :=
    isClosed_of_closure_subset fun p hp => fix_step f v hf hv hs g n hn hgn p hp
  have huniv : interior {x : M | g • x = x} = Set.univ :=
    IsClopen.eq_univ ⟨hcl, isOpen_interior⟩ hne
  intro x
  have hx : x ∈ interior {x : M | g • x = x} := by
    rw [huniv]
    exact Set.mem_univ x
  have hx' : x ∈ {x : M | g • x = x} := interior_subset hx
  exact hx'

/-- Points with trivial stabilizer contain a dense open set. -/
theorem free_dense {M : Type} [TopologicalSpace M] [ChartedSpace E24 M]
    [IsManifold I24 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {G : Type} [Group G] [Finite G] [MulAction G M] [FaithfulSMul G M] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N))
    (v : (p : M) → Fin 24 → TangentSpace I24 p)
    (hf : ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hv : ∀ p, Orthonormal ℝ (push f v p))
    (hs : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) :
    ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U, ∀ g : G, g ≠ 1 → g • p ≠ p := by
  have ho : ∀ g : {g : G // g ≠ 1}, IsOpen ({x : M | (g : G) • x = x}ᶜ) := by
    intro g
    have hcl : IsClosed {x : M | (g : G) • x = x} :=
      isClosed_eq (hs (g : G)).continuous continuous_id
    exact hcl.isOpen_compl
  have hd : ∀ g : {g : G // g ≠ 1}, Dense ({x : M | (g : G) • x = x}ᶜ) := by
    intro g
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra hne
    have hne' : (interior {x : M | (g : G) • x = x}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    have hall := fix_all f v hf hv hs (g : G) (Nat.card G) Nat.card_pos
      pow_card_eq_one' hne'
    apply g.2
    apply FaithfulSMul.eq_of_smul_eq_smul (α := M)
    intro x
    rw [hall x, one_smul]
  refine ⟨⋂ g : {g : G // g ≠ 1}, {x : M | (g : G) • x = x}ᶜ,
    isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd, ?_⟩
  intro p hp g hg hfix
  exact (Set.mem_iInter.mp hp ⟨g, hg⟩) hfix

/-- A point with trivial stabilizer has a neighbourhood with disjoint translates. -/
theorem tiles {M : Type} [TopologicalSpace M] [T2Space M]
    {G : Type} [Group G] [Finite G] [MulAction G M]
    (hc : ∀ g : G, Continuous fun x : M => g • x) (p : M)
    (hp : ∀ g : G, g ≠ 1 → g • p ≠ p) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ IsTile G W := by
  have hex : ∀ g : G, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      (g ≠ 1 → ∀ x ∈ V, g • x ∉ V) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun h => absurd hg h⟩
    · obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := t2_separation (hp g hg).symm
      refine ⟨A ∩ (fun x : M => g • x) ⁻¹' B, hA.inter (hB.preimage (hc g)),
        ⟨hpA, hpB⟩, ?_⟩
      intro _ x hx hx'
      exact Set.disjoint_left.mp hAB hx'.1 hx.2
  choose V hVo hVp hV using hex
  refine ⟨⋂ g, V g, isOpen_iInter_of_finite hVo, Set.mem_iInter.mpr hVp, ?_⟩
  intro g h hgh
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hxy' : h • y = g • x := hxy
  have hk : h⁻¹ * g ≠ 1 := fun e => hgh (inv_mul_eq_one.mp e).symm
  have hkx : (h⁻¹ * g) • x = y := by
    rw [mul_smul, ← hxy', inv_smul_smul]
  refine hV (h⁻¹ * g) hk x (Set.mem_iInter.mp hx _) ?_
  rw [hkx]
  exact Set.mem_iInter.mp hy _

theorem card_perm_eq (α : Type) [Finite α] :
    Nat.card (Equiv.Perm α) = Nat.factorial (Nat.card α) := by
  classical
  haveI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm]

/-- Orbits of a finite simple group of order divisible by 71 are trivial or large. -/
theorem orbit_gap {M : Type} {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [MulAction G M] (h71 : 71 ∣ Nat.card G) (p : M) :
    (∀ g : G, g • p = p) ∨ 71 ≤ Nat.card (MulAction.orbit G p) := by
  rcases (MonoidHom.normal_ker
    (MulAction.toPermHom G (MulAction.orbit G p))).eq_bot_or_eq_top with hb | ht
  · right
    have hinj : Function.Injective (MulAction.toPermHom G (MulAction.orbit G p)) :=
      (MonoidHom.ker_eq_bot_iff _).mp hb
    haveI : Finite (MulAction.orbit G p) :=
      (Set.finite_range (fun g : G => g • p)).to_subtype
    have hd : Nat.card G ∣ Nat.card (Equiv.Perm (MulAction.orbit G p)) :=
      Subgroup.card_dvd_of_injective _ hinj
    rw [card_perm_eq] at hd
    have hprime : Nat.Prime 71 := by norm_num
    exact hprime.dvd_factorial.mp (h71.trans hd)
  · left
    intro g
    have hmem : g ∈ (MulAction.toPermHom G (MulAction.orbit G p)).ker := by
      rw [ht]
      exact Subgroup.mem_top g
    have hg : MulAction.toPermHom G (MulAction.orbit G p) g = 1 :=
      MonoidHom.mem_ker.mp hmem
    have h1 := congrArg (fun σ : Equiv.Perm (MulAction.orbit G p) =>
      ((σ ⟨p, MulAction.mem_orbit_self p⟩ : MulAction.orbit G p) : M)) hg
    exact h1

theorem dvd_monsterOrder : 71 ∣ monsterOrder := by
  unfold monsterOrder
  exact dvd_mul_left _ _

theorem main : Hypothesis → Result := by
  rintro ⟨M, i1, i2, i3, i4, i5, i6, i7, hstr, hgen, G, j1, j2, hG, hfaith, hs⟩
  have hG' := hG
  obtain ⟨hfin, hsim, hcard⟩ := hG'
  have hgen' := hgen
  obtain ⟨N, f, v, hf, -, hfr, -, -⟩ := hgen'
  refine ⟨M, i1, i2, i3, i4, i5, i6, i7, hstr, hgen, G, j1, j2, hG, hs, ?_, ?_⟩
  · obtain ⟨U, hUo, hUd, hU⟩ := free_dense f v hf hfr.orthonormal hs
    refine ⟨U, hUo, hUd, fun p hp => ⟨?_, ?_⟩⟩
    · have hi : Function.Injective (fun g : G => g • p) := by
        intro g h e
        have e1 : g • p = h • p := e
        by_contra hne
        refine hU p hp (h⁻¹ * g) (fun e' => hne (inv_mul_eq_one.mp e').symm) ?_
        rw [mul_smul, e1, inv_smul_smul]
      exact (Nat.card_congr (Equiv.ofInjective _ hi)).symm.trans hcard
    · exact tiles (fun g => (hs g).continuous) p (hU p hp)
  · intro p
    have h71 : 71 ∣ Nat.card G := by
      rw [hcard]
      exact dvd_monsterOrder
    exact orbit_gap h71 p

theorem reverse : Result → Hypothesis := by
  rintro ⟨M, i1, i2, i3, i4, i5, i6, i7, hstr, hgen, G, j1, j2, hG, hs, hfree, -⟩
  obtain ⟨U, -, hUd, hU⟩ := hfree
  have hfaith : FaithfulSMul G M := by
    constructor
    intro g h e
    by_contra hne
    obtain ⟨p, hp⟩ := hUd.nonempty
    obtain ⟨-, W, -, hpW, hW⟩ := hU p hp
    have h1 : g • p ∈ (fun x : M => g • x) '' W := ⟨p, hpW, rfl⟩
    have h2 : g • p ∈ (fun x : M => h • x) '' W := ⟨p, hpW, (e p).symm⟩
    exact Set.disjoint_left.mp (hW g h hne) h1 h2
  exact ⟨M, i1, i2, i3, i4, i5, i6, i7, hstr, hgen, G, j1, j2, hG, hfaith, hs⟩
