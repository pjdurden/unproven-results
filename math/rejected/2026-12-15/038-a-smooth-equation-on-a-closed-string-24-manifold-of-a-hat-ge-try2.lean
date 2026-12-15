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
/-- `h` is a smooth solution of the equation `D (p, h p) = 0`. No invertibility is assumed. -/
def IsSolution {M : Type} [TopologicalSpace M] [ChartedSpace E24 M]
    (D : M × M → ℝ) (h : M → M) : Prop :=
  ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ ∀ p, D (p, h p) = 0

/-- There is a closed connected smooth string 24-manifold with A-hat genus 1 and vanishing
twisted genus, and one smooth function `D` on `M × M`, such that the equation `D (p, h p) = 0`
has exactly as many smooth solutions `h : M → M` as the Monster has elements. The solutions
pass through every zero of `D`, are closed under composition, are invertible, are determined
by their values on any nonempty open set, and form a simple group. -/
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
    ∃ D : M × M → ℝ,
      ContMDiff (I24.prod I24) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) D ∧
      Nat.card {h : M → M // IsSolution D h} = monsterOrder ∧
      (∀ p q : M, D (p, q) = 0 → ∃ h : M → M, IsSolution D h ∧ h p = q) ∧
      (∀ a b : M → M, IsSolution D a → IsSolution D b → IsSolution D (a ∘ b)) ∧
      (∀ a : M → M, IsSolution D a → ∃ b : M → M, IsSolution D b ∧ b ∘ a = id ∧ a ∘ b = id) ∧
      (∀ a b : M → M, IsSolution D a → IsSolution D b →
        (∃ W : Set M, IsOpen W ∧ W.Nonempty ∧ ∀ p ∈ W, a p = b p) → a = b) ∧
      (∀ T : Set (M → M), (∀ a ∈ T, IsSolution D a) → (∃ a ∈ T, a ≠ id) →
        (∀ a ∈ T, ∀ b ∈ T, a ∘ b ∈ T) →
        (∀ a ∈ T, ∀ s s' : M → M, IsSolution D s → IsSolution D s' → s ∘ s' = id →
          s ∘ a ∘ s' ∈ T) →
        ∀ h : M → M, IsSolution D h → h ∈ T)

-- @@ Proof
lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

/-- A self-map sending every point into its orbit has stabilising iterates. -/
lemma iter_stable {X G : Type} [Group G] [MulAction G X] [Finite G] (k : X → X)
    (hk : ∀ p, ∃ g : G, k p = g • p) (p : X) :
    k^[(Nat.card G).factorial + (Nat.card G).factorial] p = k^[(Nat.card G).factorial] p := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.card G := ⟨_, rfl⟩
  rw [← hn]
  have hu : ∀ j : ℕ, ∃ g : G, k^[j] p = g • p := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨g', hg'⟩ := hk (k^[j] p)
      refine ⟨g' * g, ?_⟩
      rw [Function.iterate_succ_apply', hg', hg, mul_smul]
  choose u hu using hu
  have hc : Fintype.card G < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin, hn, Nat.card_eq_fintype_card]
    omega
  have key : ∀ i j : ℕ, i < j → j ≤ n → u i = u j →
      k^[n.factorial + n.factorial] p = k^[n.factorial] p := by
    intro i j hij hj hu'
    have e : k^[i] p = k^[j] p := by rw [hu i, hu j, hu']
    have step : ∀ m, i ≤ m → k^[m + (j - i)] p = k^[m] p := by
      intro m hm
      have h1 : m + (j - i) = (m - i) + j := by omega
      have h2 : k^[m - i] (k^[i] p) = k^[m] p := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
      rw [h1, Function.iterate_add_apply, ← e]
      exact h2
    have steps : ∀ t m, i ≤ m → k^[m + t * (j - i)] p = k^[m] p := by
      intro t
      induction t with
      | zero => intro m _; simp
      | succ t ih =>
        intro m hm
        have h3 : m + (t + 1) * (j - i) = (m + t * (j - i)) + (j - i) := by ring
        rw [h3, step _ (le_trans hm (Nat.le_add_right _ _)), ih m hm]
    obtain ⟨t, ht⟩ : (j - i) ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    have hin : i ≤ n := by omega
    have h4 := steps t n.factorial (le_trans hin (Nat.self_le_factorial n))
    have h5 : t * (j - i) = n.factorial := (Nat.mul_comm _ _).trans ht.symm
    rw [h5] at h4
    exact h4
  obtain ⟨a, b, hab, he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => u (i : ℕ)) hc
  have he' : u (a : ℕ) = u (b : ℕ) := he
  have hab' : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
  have ha := a.isLt
  have hb := b.isLt
  rcases Nat.lt_or_gt_of_ne hab' with h | h
  · exact key _ _ h (by omega) he'
  · exact key _ _ h (by omega) he'.symm

/-- A map of class `C^1` at a point is strictly differentiable there. -/
lemma strict_of_C1 (H : E24 → E24) (x : E24) (hH : ContDiffAt ℝ 1 H x) :
    HasStrictFDerivAt H (fderiv ℝ H x) x := by
  obtain ⟨f', u, hu, hf', hd⟩ := contDiffAt_one_iff.1 hH
  have h5 : ∀ᶠ y in nhds x, HasFDerivAt H (f' y) y := Filter.eventually_of_mem hu hd
  have h3 : HasStrictFDerivAt H (f' x) x :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt h5 (hf'.continuousAt hu)
  have h4 : fderiv ℝ H x = f' x := (hd x (mem_of_mem_nhds hu)).fderiv
  rw [h4]
  exact h3

/-- First order estimate for a strictly differentiable map with derivative the identity. -/
lemma half_bound (H : E24 → E24) (x : E24)
    (hs : HasStrictFDerivAt H (ContinuousLinearMap.id ℝ E24) x) :
    ∀ᶠ y : E24 × E24 in nhds (x, x),
      ‖H y.1 - H y.2 - (y.1 - y.2)‖ ≤ (1 / 2 : ℝ) * ‖y.1 - y.2‖ := by
  have h1 : Asymptotics.IsLittleO (nhds (x, x))
      (fun y : E24 × E24 => H y.1 - H y.2 - (ContinuousLinearMap.id ℝ E24) (y.1 - y.2))
      (fun y : E24 × E24 => y.1 - y.2) := by
    first
      | exact hs.isLittleO
      | exact hasStrictFDerivAt_iff_isLittleO.1 hs
  have h2 := h1.def (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h2] with y hy
  exact hy

set_option maxHeartbeats 2000000 in
/-- A smooth map which is the identity on an open set is close to the identity, to first
order, near every point of the closure of that set. -/
lemma near_id {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] (h : M → M)
    (hh : ContMDiff I24 I24 1 h) (A : Set M) (hA : IsOpen A) (hid : ∀ q ∈ A, h q = q)
    (p : M) (hp : p ∈ closure A) (hpp : h p = p) :
    ∀ᶠ z : M × M in nhds (p, p),
      ‖(chartAt E24 p (h z.1) - chartAt E24 p (h z.2)) -
        (chartAt E24 p z.1 - chartAt E24 p z.2)‖ ≤
        (1 / 2 : ℝ) * ‖chartAt E24 p z.1 - chartAt E24 p z.2‖ := by
  have h1 := (contMDiffAt_iff.1 (hh.contMDiffAt (x := p))).2
  rw [hpp] at h1
  have hr : Set.range I24 = Set.univ := by
    first
      | exact I24.range_eq_univ
      | simp
  rw [hr, contDiffWithinAt_univ] at h1
  have hH : ContDiffAt ℝ 1
      (fun y : E24 => chartAt E24 p (h ((chartAt E24 p).symm y))) (chartAt E24 p p) := h1
  clear h1
  have hps := mem_chart_source E24 p
  generalize chartAt E24 p = e at hH hps ⊢
  obtain ⟨H, hHdef⟩ : ∃ H : E24 → E24, H = fun y => e (h (e.symm y)) := ⟨_, rfl⟩
  rw [← hHdef] at hH
  have hfd : fderiv ℝ H (e p) = ContinuousLinearMap.id ℝ E24 := by
    by_contra hne
    have hc : ContinuousAt (fderiv ℝ H) (e p) :=
      (hH.fderiv_right (m := 0) (by simp)).continuousAt
    have hW : {y | fderiv ℝ H y ≠ ContinuousLinearMap.id ℝ E24} ∈ nhds (e p) :=
      hc.preimage_mem_nhds (isOpen_ne.mem_nhds hne)
    have hW' := (e.continuousAt hps).preimage_mem_nhds hW
    have hV := Filter.inter_mem hW' (e.open_source.mem_nhds hps)
    obtain ⟨q, ⟨hq1, hq2⟩, hqA⟩ := mem_closure_iff_nhds.1 hp _ hV
    have hq1' : fderiv ℝ H (e q) ≠ ContinuousLinearMap.id ℝ E24 := hq1
    refine hq1' ?_
    have heq : H =ᶠ[nhds (e q)] id := by
      have t1 : e.symm ⁻¹' A ∈ nhds (e q) :=
        (e.continuousAt_symm (e.map_source hq2)).preimage_mem_nhds
          (by rw [e.left_inv hq2]; exact hA.mem_nhds hqA)
      filter_upwards [t1, e.open_target.mem_nhds (e.map_source hq2)] with y hy1 hy2
      rw [hHdef]
      show e (h (e.symm y)) = y
      rw [hid (e.symm y) hy1, e.right_inv hy2]
    rw [heq.fderiv_eq]
    exact fderiv_id
  have hs : HasStrictFDerivAt H (fderiv ℝ H (e p)) (e p) := strict_of_C1 H (e p) hH
  rw [hfd] at hs
  have hb := half_bound H (e p) hs
  have hpair : Filter.Tendsto (fun z : M × M => (e z.1, e z.2)) (nhds (p, p))
      (nhds (e p, e p)) := by
    have c : Filter.Tendsto e (nhds p) (nhds (e p)) := e.continuousAt hps
    have d1 : Filter.Tendsto (fun z : M × M => z.1) (nhds (p, p)) (nhds p) :=
      continuous_fst.tendsto (p, p)
    have d2 : Filter.Tendsto (fun z : M × M => z.2) (nhds (p, p)) (nhds p) :=
      continuous_snd.tendsto (p, p)
    have c1 : Filter.Tendsto (fun z : M × M => e z.1) (nhds (p, p)) (nhds (e p)) :=
      c.comp d1
    have c2 : Filter.Tendsto (fun z : M × M => e z.2) (nhds (p, p)) (nhds (e p)) :=
      c.comp d2
    exact c1.prodMk_nhds c2
  have s1 : Prod.fst ⁻¹' e.source ∈ nhds (p, p) :=
    (e.open_source.preimage continuous_fst).mem_nhds hps
  have s2 : Prod.snd ⁻¹' e.source ∈ nhds (p, p) :=
    (e.open_source.preimage continuous_snd).mem_nhds hps
  filter_upwards [hpair.eventually hb, s1, s2] with z hz hz1 hz2
  have a1 : e.symm (e z.1) = z.1 := e.left_inv hz1
  have a2 : e.symm (e z.2) = z.2 := e.left_inv hz2
  have b1 : H (e z.1) = e (h z.1) := by
    rw [hHdef]
    show e (h (e.symm (e z.1))) = e (h z.1)
    rw [a1]
  have b2 : H (e z.2) = e (h z.2) := by
    rw [hHdef]
    show e (h (e.symm (e z.2))) = e (h z.2)
    rw [a2]
  have hz' : ‖H (e z.1) - H (e z.2) - (e z.1 - e z.2)‖ ≤
      (1 / 2 : ℝ) * ‖e z.1 - e z.2‖ := hz
  rw [b1, b2] at hz'
  exact hz'

lemma sum_aux (r : ℕ) (hr : 0 < r) (a b : ℕ → E24) (v : E24)
    (hs : ∑ j ∈ Finset.range r, a j = ∑ j ∈ Finset.range r, b j)
    (hb : ∀ j ∈ Finset.range r, ‖(a j - b j) - v‖ ≤ (1 / 2 : ℝ) * ‖v‖) : v = 0 := by
  have h1 : ∑ j ∈ Finset.range r, ((a j - b j) - v) = -((r : ℝ) • v) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs, sub_self, zero_sub,
      Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have h2 : ‖∑ j ∈ Finset.range r, ((a j - b j) - v)‖ ≤
      ∑ _j ∈ Finset.range r, ((1 / 2 : ℝ) * ‖v‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hb)
  have h0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [h1, norm_neg, norm_smul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.norm_of_nonneg h0] at h2
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
  have h3 : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := le_of_mul_le_mul_left h2 hr'
  have h4 : ‖v‖ ≤ 0 := by linarith
  exact norm_le_zero_iff.1 h4

/-- Rigidity: a smooth self-map of a connected manifold with stabilising iterates, equal to
the identity on a nonempty open set, is the identity. -/
lemma rigid {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] [T2Space M]
    [PreconnectedSpace M] (k : M → M) (hk : ContMDiff I24 I24 1 k) (r : ℕ) (hr : 0 < r)
    (hit : ∀ p, k^[r + r] p = k^[r] p) (A : Set M) (hA : IsOpen A) (hne : A.Nonempty)
    (hid : ∀ q ∈ A, k q = q) : ∀ p, k p = p := by
  have hcont : Continuous k := hk.continuous
  have hcl : IsClosed {q : M | k q = q} := isClosed_eq hcont continuous_id
  have hB : IsClosed (interior {q : M | k q = q}) := by
    refine isClosed_of_closure_subset ?_
    intro p hp
    have hpp : k p = p := (hcl.closure_subset_iff.2 interior_subset) hp
    have hsm : ∀ j : ℕ, ContMDiff I24 I24 1 (k^[j]) := by
      intro j
      induction j with
      | zero =>
        rw [Function.iterate_zero]
        exact contMDiff_id
      | succ j ih =>
        rw [Function.iterate_succ']
        exact hk.comp ih
    have hfix : ∀ j : ℕ, ∀ q ∈ interior {q : M | k q = q}, k^[j] q = q := by
      intro j q hq
      have hq' : k q = q := interior_subset hq
      exact Function.iterate_fixed hq' j
    have hall : ∀ᶠ z : M × M in nhds (p, p), ∀ j ∈ Finset.range r,
        ‖(chartAt E24 p (k^[r + j] z.1) - chartAt E24 p (k^[r + j] z.2)) -
          (chartAt E24 p z.1 - chartAt E24 p z.2)‖ ≤
          (1 / 2 : ℝ) * ‖chartAt E24 p z.1 - chartAt E24 p z.2‖ := by
      rw [Filter.eventually_all_finset]
      intro j _
      exact near_id (k^[r + j]) (hsm _) _ isOpen_interior (hfix _) p hp
        (Function.iterate_fixed hpp _)
    have hcp : Continuous (fun q : M => (q, k q)) := by fun_prop
    have hpair : Filter.Tendsto (fun q : M => (q, k q)) (nhds p) (nhds (p, k p)) :=
      hcp.tendsto p
    rw [hpp] at hpair
    have hs1 : (chartAt E24 p).source ∈ nhds p :=
      (chartAt E24 p).open_source.mem_nhds (mem_chart_source E24 p)
    have hs2 : k ⁻¹' (chartAt E24 p).source ∈ nhds p :=
      (hcont.continuousAt (x := p)).preimage_mem_nhds (by rw [hpp]; exact hs1)
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hpair.eventually hall, hs1, hs2] with q hq hq1 hq2
    show k q = q
    have t1 : ∀ j : ℕ, k^[r + j] (k q) = k^[r + (j + 1)] q := fun j =>
      (Function.iterate_succ_apply k (r + j) q).symm
    have hsum : ∑ j ∈ Finset.range r, chartAt E24 p (k^[r + j] (k q)) =
        ∑ j ∈ Finset.range r, chartAt E24 p (k^[r + j] q) := by
      have t2 := Finset.sum_range_succ (fun j => chartAt E24 p (k^[r + j] q)) r
      have t3 := Finset.sum_range_succ' (fun j => chartAt E24 p (k^[r + j] q)) r
      have t4 : chartAt E24 p (k^[r + r] q) = chartAt E24 p (k^[r + 0] q) :=
        congrArg (fun x => chartAt E24 p x) (hit q)
      have t5 : (∑ j ∈ Finset.range r, chartAt E24 p (k^[r + (j + 1)] q)) +
          chartAt E24 p (k^[r + 0] q) =
          (∑ j ∈ Finset.range r, chartAt E24 p (k^[r + j] q)) +
          chartAt E24 p (k^[r + r] q) := t3.symm.trans t2
      rw [t4] at t5
      have t6 : ∑ j ∈ Finset.range r, chartAt E24 p (k^[r + j] (k q)) =
          ∑ j ∈ Finset.range r, chartAt E24 p (k^[r + (j + 1)] q) :=
        Finset.sum_congr rfl (fun j _ => congrArg (fun x => chartAt E24 p x) (t1 j))
      exact t6.trans (add_right_cancel t5)
    have hv := sum_aux r hr (fun j => chartAt E24 p (k^[r + j] q))
      (fun j => chartAt E24 p (k^[r + j] (k q)))
      (chartAt E24 p q - chartAt E24 p (k q)) hsum.symm hq
    exact ((chartAt E24 p).injOn hq1 hq2 (sub_eq_zero.1 hv)).symm
  have hsub : A ⊆ interior {q : M | k q = q} :=
    interior_maximal (fun q hq => hid q hq) hA
  have hclopen : IsClopen (interior {q : M | k q = q}) := ⟨hB, isOpen_interior⟩
  have huniv : interior {q : M | k q = q} = Set.univ := hclopen.eq_univ (hne.mono hsub)
  intro p
  have hp : p ∈ interior {q : M | k q = q} := by
    rw [huniv]
    exact Set.mem_univ p
  exact interior_subset hp

section Action

variable {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {G : Type} [Group G] [MulAction G M] [Finite G]

/-- A smooth map sending every point into its orbit is given by one group element. -/
lemma solution_is
    (hG : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p))
    (h : M → M) (hh : ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (ho : ∀ p, ∃ g : G, h p = g • p) : ∃ g : G, ∀ p, h p = g • p := by
  have hcl : ∀ g : G, IsClosed {p : M | h p = g • p} := fun g =>
    isClosed_eq hh.continuous (hG g).continuous
  have hU : ⋃ g : G, {p : M | h p = g • p} = Set.univ :=
    Set.eq_univ_of_forall (fun p => Set.mem_iUnion.2 (ho p))
  obtain ⟨g, hg⟩ := nonempty_interior_of_iUnion_of_closed hcl hU
  refine ⟨g, ?_⟩
  have k1 : ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g⁻¹ • h p) :=
    (hG g⁻¹).comp hh
  have k2 : ContMDiff I24 I24 1 (fun p : M => g⁻¹ • h p) := k1.of_le one_le_infty
  have k3 : ∀ p : M, ∃ g' : G, (fun p : M => g⁻¹ • h p) p = g' • p := by
    intro p
    obtain ⟨a, ha⟩ := ho p
    refine ⟨g⁻¹ * a, ?_⟩
    show g⁻¹ • h p = (g⁻¹ * a) • p
    rw [ha, mul_smul]
  have k4 : ∀ q ∈ interior {p : M | h p = g • p}, (fun p : M => g⁻¹ • h p) q = q := by
    intro q hq
    have hq' : h q = g • q := interior_subset hq
    show g⁻¹ • h q = q
    rw [hq', inv_smul_smul]
  have hk := rigid (fun p : M => g⁻¹ • h p) k2 (Nat.card G).factorial
    (Nat.factorial_pos _) (iter_stable (G := G) _ k3) _ isOpen_interior hg k4
  intro p
  have hkp : g⁻¹ • h p = p := hk p
  exact inv_smul_eq_iff.1 hkp

/-- Two group elements that agree on a nonempty open set agree everywhere. -/
lemma agree_everywhere
    (hG : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p))
    (a b : G) (W : Set M) (hW : IsOpen W) (hne : W.Nonempty)
    (hab : ∀ p ∈ W, a • p = b • p) : ∀ p : M, a • p = b • p := by
  have k2 : ContMDiff I24 I24 1 (fun p : M => (a⁻¹ * b) • p) :=
    (hG (a⁻¹ * b)).of_le one_le_infty
  have k3 : ∀ p : M, ∃ g' : G, (fun p : M => (a⁻¹ * b) • p) p = g' • p :=
    fun p => ⟨a⁻¹ * b, rfl⟩
  have k4 : ∀ q ∈ W, (fun p : M => (a⁻¹ * b) • p) q = q := by
    intro q hq
    show (a⁻¹ * b) • q = q
    rw [mul_smul, ← hab q hq, inv_smul_smul]
  have hk := rigid (fun p : M => (a⁻¹ * b) • p) k2 (Nat.card G).factorial
    (Nat.factorial_pos _) (iter_stable (G := G) _ k3) W hW hne k4
  intro p
  have hkp : (a⁻¹ * b) • p = p := hk p
  rw [mul_smul] at hkp
  exact (inv_smul_eq_iff.1 hkp).symm

lemma sol_iff
    (hG : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p))
    (D : M × M → ℝ) (hD : ∀ p q : M, D (p, q) = 0 ↔ ∃ g : G, q = g • p) (h : M → M) :
    IsSolution D h ↔ ∃ g : G, h = fun p : M => g • p := by
  constructor
  · intro hh
    obtain ⟨g, hg⟩ := solution_is hG h hh.1 (fun p => (hD p (h p)).1 (hh.2 p))
    exact ⟨g, funext hg⟩
  · rintro ⟨g, rfl⟩
    exact ⟨hG g, fun p => (hD p _).2 ⟨g, rfl⟩⟩

lemma sol_card [FaithfulSMul G M]
    (hG : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p))
    (D : M × M → ℝ) (hD : ∀ p q : M, D (p, q) = 0 ↔ ∃ g : G, q = g • p) :
    Nat.card {h : M → M // IsSolution D h} = Nat.card G := by
  let F : G → {h : M → M // IsSolution D h} :=
    fun g => ⟨fun p : M => g • p, (sol_iff hG D hD _).2 ⟨g, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      have h1 : (fun p : M => a • p) = (fun p : M => b • p) := congrArg Subtype.val hab
      exact FaithfulSMul.eq_of_smul_eq_smul (fun p : M => congrFun h1 p)
    · rintro ⟨h, hh⟩
      obtain ⟨g, hg⟩ := (sol_iff hG D hD h).1 hh
      exact ⟨g, Subtype.ext hg.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm

lemma sol_simple [IsSimpleGroup G]
    (hG : ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p))
    (D : M × M → ℝ) (hD : ∀ p q : M, D (p, q) = 0 ↔ ∃ g : G, q = g • p)
    (T : Set (M → M)) (hT : ∀ a ∈ T, IsSolution D a) (hne : ∃ a ∈ T, a ≠ id)
    (hmul : ∀ a ∈ T, ∀ b ∈ T, a ∘ b ∈ T)
    (hconj : ∀ a ∈ T, ∀ s s' : M → M, IsSolution D s → IsSolution D s' → s ∘ s' = id →
      s ∘ a ∘ s' ∈ T) :
    ∀ h : M → M, IsSolution D h → h ∈ T := by
  obtain ⟨h0, h0T, h0ne⟩ := hne
  obtain ⟨g0, hg0⟩ := (sol_iff hG D hD h0).1 (hT h0 h0T)
  rw [hg0] at h0T h0ne
  have hsol : ∀ g : G, IsSolution D (fun p : M => g • p) := fun g =>
    (sol_iff hG D hD _).2 ⟨g, rfl⟩
  have tmul : ∀ a b : G, (fun p : M => a • p) ∈ T → (fun p : M => b • p) ∈ T →
      (fun p : M => (a * b) • p) ∈ T := by
    intro a b ha hb
    have e : (fun p : M => (a * b) • p) = (fun p : M => a • p) ∘ (fun p : M => b • p) :=
      funext fun p => mul_smul a b p
    rw [e]
    exact hmul _ ha _ hb
  have tpow : ∀ a : G, (fun p : M => a • p) ∈ T → ∀ n : ℕ,
      (fun p : M => a ^ (n + 1) • p) ∈ T := by
    intro a ha n
    induction n with
    | zero =>
      have e : a ^ (0 + 1) = a := by simp
      rw [e]
      exact ha
    | succ n ih =>
      have e : a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ a (n + 1)
      rw [e]
      exact tmul _ _ ih ha
  have hpos : 0 < Nat.card G := Nat.card_pos
  have tone : (fun p : M => (1 : G) • p) ∈ T := by
    have h1 := tpow g0 h0T (Nat.card G - 1)
    have e : g0 ^ (Nat.card G - 1 + 1) = 1 := by
      rw [Nat.sub_add_cancel hpos]
      exact pow_card_eq_one'
    rw [e] at h1
    exact h1
  have tinv : ∀ a : G, (fun p : M => a • p) ∈ T → (fun p : M => a⁻¹ • p) ∈ T := by
    intro a ha
    have h1 := tpow a ha (Nat.card G + Nat.card G - 2)
    have e : a ^ (Nat.card G + Nat.card G - 2 + 1) = a⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have e1 : Nat.card G + Nat.card G - 2 + 1 + 1 = Nat.card G + Nat.card G := by omega
      have e2 : a ^ Nat.card G = 1 := pow_card_eq_one'
      rw [← pow_succ, e1, pow_add, e2, one_mul]
    rw [e] at h1
    exact h1
  have tconj : ∀ a : G, (fun p : M => a • p) ∈ T → ∀ g : G,
      (fun p : M => (g * a * g⁻¹) • p) ∈ T := by
    intro a ha g
    have h1 := hconj _ ha (fun p : M => g • p) (fun p : M => g⁻¹ • p) (hsol g) (hsol g⁻¹)
      (funext fun p => smul_inv_smul g p)
    have e : (fun p : M => (g * a * g⁻¹) • p) =
        (fun p : M => g • p) ∘ (fun p : M => a • p) ∘ (fun p : M => g⁻¹ • p) := by
      funext p
      show (g * a * g⁻¹) • p = g • (a • (g⁻¹ • p))
      rw [mul_smul, mul_smul]
    rw [e]
    exact h1
  obtain ⟨K, hK⟩ : ∃ K : Subgroup G, ∀ a : G, a ∈ K ↔ (fun p : M => a • p) ∈ T :=
    ⟨{ carrier := {a : G | (fun p : M => a • p) ∈ T}
       mul_mem' := fun {a b} ha hb => tmul a b ha hb
       one_mem' := tone
       inv_mem' := fun {a} ha => tinv a ha }, fun a => Iff.rfl⟩
  have hN : K.Normal := ⟨fun a ha g => (hK _).2 (tconj a ((hK a).1 ha) g)⟩
  have hbt : K = ⊥ ∨ K = ⊤ := by
    haveI := hN
    exact IsSimpleGroup.eq_bot_or_eq_top_of_normal K
  rcases hbt with hb | ht
  · exfalso
    have hm : g0 ∈ K := (hK g0).2 h0T
    rw [hb] at hm
    have h1 : g0 = 1 := Subgroup.mem_bot.1 hm
    apply h0ne
    funext p
    show g0 • p = p
    rw [h1, one_smul]
  · intro h hh
    obtain ⟨g, hg⟩ := (sol_iff hG D hD h).1 hh
    rw [hg]
    refine (hK g).1 ?_
    rw [ht]
    exact Subgroup.mem_top g

end Action

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- A smooth function of two smooth real functions is smooth. -/
lemma smooth_two (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (a b : X → ℝ)
    (ha : ContMDiff J (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hb : ContMDiff J (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b) :
    ContMDiff J (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => F (a x, b x)) := by
  have hab : ContMDiff J (modelWithCornersSelf ℝ (ℝ × ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (a x, b x)) := by
    first
      | exact ha.prodMk_space hb
      | simpa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] using ha.prodMk hb
  exact hF.contMDiff.comp hab

lemma smooth_prod {ι : Type} (s : Finset ι) (a : ι → X → ℝ)
    (h : ∀ i, ContMDiff J (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (a i)) :
    ContMDiff J (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => ∏ i ∈ s, a i x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.prod_empty]
    exact contMDiff_const
  · intro i t hi ih
    simp only [Finset.prod_insert hi]
    exact smooth_two (fun z : ℝ × ℝ => z.1 * z.2) (contDiff_fst.mul contDiff_snd)
      (a i) (fun x => ∏ i ∈ t, a i x) (h i) ih

lemma smooth_sum {ι : Type} (s : Finset ι) (a : ι → X → ℝ)
    (h : ∀ i, ContMDiff J (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (a i)) :
    ContMDiff J (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => ∑ i ∈ s, a i x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact contMDiff_const
  · intro i t hi ih
    simp only [Finset.sum_insert hi]
    exact smooth_two (fun z : ℝ × ℝ => z.1 + z.2) (contDiff_fst.add contDiff_snd)
      (a i) (fun x => ∑ i ∈ t, a i x) (h i) ih

lemma smooth_coord {N : ℕ} (u : X → EuclideanSpace ℝ (Fin N))
    (hu : ContMDiff J (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) u) (i : Fin N) :
    ContMDiff J (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => u x i) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin N) => y i) := by
    first
      | exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff
      | exact contDiff_euclidean.1 contDiff_id i
      | fun_prop
  exact h.contMDiff.comp hu

set_option maxHeartbeats 2000000 in
/-- The product over the group of the squared distances is smooth. -/
lemma smoothD_gen {G : Type} [Group G] [MulAction G X] [Fintype G] {N : ℕ}
    (f : X → EuclideanSpace ℝ (Fin N))
    (hf : ContMDiff J (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hG : ∀ g : G, ContMDiff J J ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : X => g • p)) :
    ContMDiff (J.prod J) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X × X => ∏ g : G, ∑ i : Fin N, (f z.2 i - f (g • z.1) i) ^ 2) := by
  have h2 : ContMDiff (J.prod J) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : X × X => f z.2) := hf.comp contMDiff_snd
  have h1 : ∀ g : G, ContMDiff (J.prod J)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : X × X => f (g • z.1)) := fun g =>
    hf.comp ((hG g).comp contMDiff_fst)
  refine smooth_prod Finset.univ
    (fun (g : G) (z : X × X) => ∑ i : Fin N, (f z.2 i - f (g • z.1) i) ^ 2) (fun g => ?_)
  refine smooth_sum Finset.univ
    (fun (i : Fin N) (z : X × X) => (f z.2 i - f (g • z.1) i) ^ 2) (fun i => ?_)
  exact smooth_two (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) ((contDiff_fst.sub contDiff_snd).pow 2)
    (fun z : X × X => f z.2 i) (fun z : X × X => f (g • z.1) i)
    (smooth_coord (fun z : X × X => f z.2) h2 i)
    (smooth_coord (fun z : X × X => f (g • z.1)) (h1 g) i)

end Smooth

lemma zeroD {M G : Type} [Group G] [MulAction G M] [Fintype G] {N : ℕ}
    (f : M → EuclideanSpace ℝ (Fin N)) (hinj : Function.Injective f) (p q : M) :
    (∏ g : G, ∑ i : Fin N, (f q i - f (g • p) i) ^ 2) = 0 ↔ ∃ g : G, q = g • p := by
  constructor
  · intro h0
    obtain ⟨g, _, hg⟩ := Finset.prod_eq_zero_iff.1 h0
    have hg' : ∑ i : Fin N, (f q i - f (g • p) i) ^ 2 = 0 := hg
    have hn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (f q i - f (g • p) i) ^ 2 :=
      fun i _ => sq_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 hg'
    refine ⟨g, hinj ?_⟩
    ext i
    have h2 : (f q i - f (g • p) i) ^ 2 = 0 := h1 i (Finset.mem_univ i)
    have h3 : f q i - f (g • p) i = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    exact sub_eq_zero.1 h3
  · rintro ⟨g, rfl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ g) (by simp)

set_option maxHeartbeats 2000000 in
theorem main : Hypothesis → Result := by
  rintro ⟨M, i1, i2, i3, i4, i5, i6, i7, hS, hgen, G, j1, j2, hMon, hfaith, hG⟩
  refine ⟨M, i1, i2, i3, i4, i5, i6, i7, hS, hgen, ?_⟩
  obtain ⟨N, f, v, hf, hinj, hrest⟩ := hgen
  obtain ⟨hfin, hsimp, hcard⟩ := hMon
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨D, hDdef⟩ : ∃ D : M × M → ℝ,
      D = fun z : M × M => ∏ g : G, ∑ i : Fin N, (f z.2 i - f (g • z.1) i) ^ 2 := ⟨_, rfl⟩
  have hsm : ContMDiff (I24.prod I24) (modelWithCornersSelf ℝ ℝ)
      ((⊤ : ℕ∞) : WithTop ℕ∞) D := by
    rw [hDdef]
    exact smoothD_gen f hf hG
  have hD : ∀ p q : M, D (p, q) = 0 ↔ ∃ g : G, q = g • p := by
    intro p q
    rw [hDdef]
    exact zeroD f hinj p q
  have S := sol_iff hG D hD
  refine ⟨D, hsm, (sol_card hG D hD).trans hcard, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h0
    obtain ⟨g, hg⟩ := (hD p q).1 h0
    exact ⟨fun p : M => g • p, (S _).2 ⟨g, rfl⟩, hg.symm⟩
  · intro a b ha hb
    obtain ⟨g, hg⟩ := (S a).1 ha
    obtain ⟨g', hg'⟩ := (S b).1 hb
    refine (S _).2 ⟨g * g', ?_⟩
    rw [hg, hg']
    funext p
    exact (mul_smul g g' p).symm
  · intro a ha
    obtain ⟨g, hg⟩ := (S a).1 ha
    refine ⟨fun p : M => g⁻¹ • p, (S _).2 ⟨g⁻¹, rfl⟩, ?_, ?_⟩
    · rw [hg]
      funext p
      exact inv_smul_smul g p
    · rw [hg]
      funext p
      exact smul_inv_smul g p
  · intro a b ha hb hW
    obtain ⟨W, hWo, hWne, hWe⟩ := hW
    obtain ⟨g, hg⟩ := (S a).1 ha
    obtain ⟨g', hg'⟩ := (S b).1 hb
    rw [hg, hg'] at hWe
    rw [hg, hg']
    exact funext (agree_everywhere hG g g' W hWo hWne (fun p hp => hWe p hp))
  · intro T hT hne hmul hconj
    exact sol_simple hG D hD T hT hne hmul hconj
