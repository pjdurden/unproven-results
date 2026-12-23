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
/-- The union of the closed unit balls centred at the points of `C`. -/
def ballUnion (C : Set E3) : Set E3 := ⋃ c ∈ C, Metric.closedBall c 1

/-- Every arrangement of unit balls with centres at mutual distance at least 2 has upper
density at most the maximal packing density of any bounded convex set with nonempty
interior (closed or not). -/
def Result : Prop :=
  ∀ C : Set E3, C.Pairwise (fun x y => 2 ≤ dist x y) →
  ∀ L : Set E3, Convex ℝ L → Bornology.IsBounded L → (interior L).Nonempty →
    upperDensity (ballUnion C) ≤ packingDensity L

-- @@ Proof
open MeasureTheory

/-- Translations of the unit ball to the points of `C`. -/
def transPacking (C : Set E3) : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  (fun c => (LinearIsometryEquiv.refl ℝ E3, c)) '' C

/-- The rigid motion `x ↦ A x + v` as a homeomorphism. -/
def rigidHomeo (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : E3 ≃ₜ E3 :=
  A.toHomeomorph.trans (Homeomorph.addRight v)

lemma rigidCopy_eq (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    rigidCopy K A v = rigidHomeo A v '' K := rfl

lemma rigidCopy_refl_ball (c : E3) :
    rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) c =
      Metric.closedBall c 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall] at hx ⊢
    simpa [dist_eq_norm] using hx
  · intro hy
    refine ⟨y - c, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hy ⊢
      simpa [dist_eq_norm] using hy
    · simp

lemma disjoint_interior_closedBall {a b : E3} (h : 2 ≤ dist a b) :
    Disjoint (interior (Metric.closedBall a 1)) (interior (Metric.closedBall b 1)) := by
  rw [interior_closedBall a one_ne_zero, interior_closedBall b one_ne_zero, Set.disjoint_left]
  intro z hza hzb
  rw [Metric.mem_ball] at hza hzb
  rw [dist_comm] at hza hzb
  have := dist_triangle_right a b z
  linarith

lemma upperDensity_ballUnion_le (C : Set E3) (hC : C.Pairwise (fun x y => 2 ≤ dist x y)) :
    upperDensity (ballUnion C) ≤ packingDensity (Metric.closedBall (0 : E3) 1) := by
  have hP : IsPacking (Metric.closedBall (0 : E3) 1) (transPacking C) := by
    unfold transPacking
    refine ⟨?_, ?_⟩
    · rintro p ⟨c, -, rfl⟩
      exact LinearMap.det_id
    · rintro p ⟨a, ha, rfl⟩ q ⟨b, hb, rfl⟩ hpq
      have hab : a ≠ b := by
        rintro rfl
        exact hpq rfl
      show Disjoint
        (interior (rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) a))
        (interior (rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) b))
      rw [rigidCopy_refl_ball, rigidCopy_refl_ball]
      exact disjoint_interior_closedBall (hC ha hb hab)
  have hU : (⋃ p ∈ transPacking C, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2)
      = ballUnion C := by
    unfold transPacking ballUnion
    rw [Set.biUnion_image]
    simp only [rigidCopy_refl_ball]
  rw [← hU]
  unfold packingDensity
  exact le_iSup₂_of_le (transPacking C) hP le_rfl

lemma convex_rigidCopy {L : Set E3} (hL : Convex ℝ L) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    Convex ℝ (rigidCopy L A v) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
  refine ⟨s • a + t • b, hL ha hb hs ht hst, ?_⟩
  simp only [map_add, map_smul]
  calc s • A a + t • A b + v = s • A a + t • A b + (s + t) • v := by rw [hst, one_smul]
    _ = s • (A a + v) + t • (A b + v) := by
        rw [add_smul, smul_add, smul_add]
        abel

lemma rigidCopy_subset_closure (L : Set E3) (p : (E3 ≃ₗᵢ[ℝ] E3) × E3) :
    rigidCopy L p.1 p.2 ⊆ rigidCopy (closure L) p.1 p.2 := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, subset_closure hx, rfl⟩

lemma packing_countable {L : Set E3} (hne : (interior L).Nonempty)
    (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (hP : IsPacking (closure L) P) : P.Countable := by
  have hPD : P.PairwiseDisjoint
      (fun p : (E3 ≃ₗᵢ[ℝ] E3) × E3 => interior (rigidCopy (closure L) p.1 p.2)) := by
    intro p hp q hq hpq
    show Disjoint (interior (rigidCopy (closure L) p.1 p.2))
      (interior (rigidCopy (closure L) q.1 q.2))
    exact hP.2 hp hq hpq
  refine Set.PairwiseDisjoint.countable_of_isOpen hPD (fun p _ => isOpen_interior) ?_
  intro p _
  obtain ⟨x, hx⟩ := hne
  have hx' : rigidHomeo p.1 p.2 x ∈ interior (rigidCopy L p.1 p.2) := by
    rw [rigidCopy_eq, ← Homeomorph.image_interior]
    exact Set.mem_image_of_mem _ hx
  exact ⟨_, interior_mono (rigidCopy_subset_closure L p) hx'⟩

lemma packingDensity_closure_le {L : Set E3} (hL : Convex ℝ L)
    (hne : (interior L).Nonempty) :
    packingDensity (closure L) ≤ packingDensity L := by
  unfold packingDensity
  refine iSup₂_le fun P hP => ?_
  have hcopy : ∀ p : (E3 ≃ₗᵢ[ℝ] E3) × E3,
      rigidCopy (closure L) p.1 p.2 = closure (rigidCopy L p.1 p.2) := by
    intro p
    rw [rigidCopy_eq, rigidCopy_eq, Homeomorph.image_closure]
  have hP' : IsPacking L P := by
    refine ⟨hP.1, ?_⟩
    intro p hp q hq hpq
    exact Disjoint.mono (interior_mono (rigidCopy_subset_closure L p))
      (interior_mono (rigidCopy_subset_closure L q)) (hP.2 hp hq hpq)
  have hcount : P.Countable := packing_countable hne P hP
  have hnull : volume (⋃ p ∈ P, frontier (rigidCopy L p.1 p.2)) = 0 := by
    rw [measure_biUnion_null_iff hcount]
    intro p _
    exact (convex_rigidCopy hL p.1 p.2).addHaar_frontier volume
  have hcover : (⋃ p ∈ P, rigidCopy (closure L) p.1 p.2) ⊆
      (⋃ p ∈ P, rigidCopy L p.1 p.2) ∪ ⋃ p ∈ P, frontier (rigidCopy L p.1 p.2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    by_cases h : x ∈ rigidCopy L p.1 p.2
    · exact Set.mem_union_left _ (Set.mem_biUnion hp h)
    · refine Set.mem_union_right _ (Set.mem_biUnion hp ?_)
      rw [hcopy p] at hxp
      show x ∈ closure (rigidCopy L p.1 p.2) \ interior (rigidCopy L p.1 p.2)
      exact ⟨hxp, fun hi => h (interior_subset hi)⟩
  refine le_iSup₂_of_le P hP' ?_
  unfold upperDensity
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun R => ?_)
  have hvol : volume ((⋃ p ∈ P, rigidCopy (closure L) p.1 p.2) ∩ Metric.ball (0 : E3) R)
      ≤ volume ((⋃ p ∈ P, rigidCopy L p.1 p.2) ∩ Metric.ball (0 : E3) R) := by
    calc volume ((⋃ p ∈ P, rigidCopy (closure L) p.1 p.2) ∩ Metric.ball (0 : E3) R)
        ≤ volume (((⋃ p ∈ P, rigidCopy L p.1 p.2) ∩ Metric.ball (0 : E3) R) ∪
            ⋃ p ∈ P, frontier (rigidCopy L p.1 p.2)) := by
          apply measure_mono
          rintro x ⟨hx1, hx2⟩
          rcases hcover hx1 with h | h
          · exact Set.mem_union_left _ ⟨h, hx2⟩
          · exact Set.mem_union_right _ h
      _ ≤ volume ((⋃ p ∈ P, rigidCopy L p.1 p.2) ∩ Metric.ball (0 : E3) R) +
            volume (⋃ p ∈ P, frontier (rigidCopy L p.1 p.2)) := measure_union_le _ _
      _ = volume ((⋃ p ∈ P, rigidCopy L p.1 p.2) ∩ Metric.ball (0 : E3) R) := by
          rw [hnull, add_zero]
  try dsimp only
  first
    | exact ENNReal.div_le_div_right hvol _
    | gcongr

theorem main : Hypothesis → Result := by
  intro hH C hC L hL hb hne
  have hK : IsConvexBody (closure L) :=
    ⟨hL.closure, hb.isCompact_closure, hne.mono (interior_mono subset_closure)⟩
  calc upperDensity (ballUnion C) ≤ packingDensity (Metric.closedBall (0 : E3) 1) :=
        upperDensity_ballUnion_le C hC
    _ ≤ packingDensity (closure L) := hH _ hK
    _ ≤ packingDensity L := packingDensity_closure_le hL hne
