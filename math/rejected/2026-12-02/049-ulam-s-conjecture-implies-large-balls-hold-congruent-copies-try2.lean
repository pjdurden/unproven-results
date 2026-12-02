-- @@ Hyp
/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A convex body: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E3) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- The image of `K` under the rigid motion `x ↦ A x + v`. -/
def rigidCopy (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : Set E3 :=
  (fun x => A x + v) '' K

/-- A packing of `K`: a set of rigid motions (orientation-preserving isometries
plus translations) whose images of `K` have pairwise disjoint interiors. -/
def IsPacking (K : Set E3) (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) : Prop :=
  (∀ p ∈ P, LinearMap.det (p.1.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) ∧
  P.Pairwise (fun p q =>
    Disjoint (interior (rigidCopy K p.1 p.2)) (interior (rigidCopy K q.1 q.2)))

/-- Upper density of a set: the limsup, as `R → ∞`, of the fraction of the ball
of radius `R` around the origin that the set covers. -/
def upperDensity (U : Set E3) : ENNReal :=
  Filter.limsup
    (fun R : ℝ => MeasureTheory.volume (U ∩ Metric.ball (0 : E3) R) /
      MeasureTheory.volume (Metric.ball (0 : E3) R))
    Filter.atTop

/-- The maximal packing density of `K`: the supremum of the upper densities of
all packings by congruent copies of `K`. -/
def packingDensity (K : Set E3) : ENNReal :=
  ⨆ (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (_ : IsPacking K P),
    upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2)

/-- Ulam's packing conjecture: no convex body in ℝ³ has a smaller maximal
packing density than the ball. -/
def Hypothesis : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    packingDensity (Metric.closedBall (0 : E3) 1) ≤ packingDensity K

-- @@ Stmt
/-- For every convex body `K` and every `c` below the packing density of the
unit ball, arbitrarily large balls `B_R` contain a family of congruent copies of
`K` with disjoint interiors, all inside the ball of radius `R + diam K`, filling
volume at least `c · vol(B_R)`. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    ∀ c : ENNReal, c < packingDensity (Metric.closedBall (0 : E3) 1) →
    ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ ∃ F : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3),
      IsPacking K F ∧
      (∀ p ∈ F, rigidCopy K p.1 p.2 ⊆ Metric.closedBall (0 : E3) (R + Metric.diam K)) ∧
      c * MeasureTheory.volume (Metric.ball (0 : E3) R) ≤
        MeasureTheory.volume (⋃ p ∈ F, rigidCopy K p.1 p.2)

-- @@ Proof
lemma rigidCopy_subset_closedBall {K : Set E3} (hK : IsCompact K)
    (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) (R : ℝ)
    (h : (rigidCopy K A v ∩ Metric.ball (0 : E3) R).Nonempty) :
    rigidCopy K A v ⊆ Metric.closedBall (0 : E3) (R + Metric.diam K) := by
  obtain ⟨y, hy1, hy⟩ := h
  obtain ⟨b, hb, hby⟩ := hy1
  intro x hx
  obtain ⟨a, ha, hax⟩ := hx
  have hby' : A b + v = y := hby
  have hax' : A a + v = x := hax
  rw [Metric.mem_closedBall]
  rw [Metric.mem_ball] at hy
  have hd : dist x y = dist a b := by
    rw [← hax', ← hby', dist_add_right, LinearIsometryEquiv.dist_map]
  have hab : dist a b ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK.isBounded ha hb
  have htri := dist_triangle x y 0
  linarith

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  intro K hK c hc R₀
  have h0 := hH K hK
  obtain ⟨_, hKc, _⟩ := hK
  have h1 : c < packingDensity K := lt_of_lt_of_le hc h0
  unfold packingDensity at h1
  obtain ⟨P, hP⟩ := lt_iSup_iff.mp h1
  obtain ⟨hPk, hlt⟩ := lt_iSup_iff.mp hP
  unfold upperDensity at hlt
  have hfreq := Filter.frequently_lt_of_lt_limsup (h := hlt)
  obtain ⟨R, hRc, hR⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop R₀)).exists
  unfold IsPacking at hPk
  refine ⟨R, hR, {p ∈ P | (rigidCopy K p.1 p.2 ∩ Metric.ball (0 : E3) R).Nonempty},
    ?_, ?_, ?_⟩
  · unfold IsPacking
    exact ⟨fun p hp => hPk.1 p hp.1, hPk.2.mono (Set.sep_subset _ _)⟩
  · intro p hp
    exact rigidCopy_subset_closedBall hKc p.1 p.2 R hp.2
  · have h2 : c * MeasureTheory.volume (Metric.ball (0 : E3) R) ≤
        MeasureTheory.volume
          ((⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ Metric.ball (0 : E3) R) :=
      ENNReal.mul_le_of_le_div hRc.le
    refine h2.trans (MeasureTheory.measure_mono ?_)
    intro x hx
    obtain ⟨hxU, hxB⟩ := hx
    rw [Set.mem_iUnion₂] at hxU ⊢
    obtain ⟨p, hp, hxp⟩ := hxU
    exact ⟨p, Set.mem_sep hp ⟨x, hxp, hxB⟩, hxp⟩
