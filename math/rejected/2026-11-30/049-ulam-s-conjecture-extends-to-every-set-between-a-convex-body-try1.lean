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
/-- A rough convex body: any set squeezed between a convex body and its interior. -/
def IsRoughConvexBody (S : Set E3) : Prop :=
  ∃ K : Set E3, IsConvexBody K ∧ interior K ⊆ S ∧ S ⊆ K

/-- No rough convex body has smaller maximal packing density than the unit ball. -/
def Result : Prop :=
  ∀ S : Set E3, IsRoughConvexBody S →
    packingDensity (Metric.closedBall (0 : E3) 1) ≤ packingDensity S

-- @@ Proof
/-- The rigid motion `x ↦ A x + v` as a homeomorphism. -/
def rigidHomeo (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : E3 ≃ₜ E3 :=
  A.toHomeomorph.trans (Homeomorph.addRight v)

lemma rigidHomeo_apply (A : E3 ≃ₗᵢ[ℝ] E3) (v x : E3) : rigidHomeo A v x = A x + v := rfl

lemma rigidCopy_eq (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    rigidCopy K A v = rigidHomeo A v '' K := rfl

lemma interior_rigidCopy (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    interior (rigidCopy K A v) = rigidCopy (interior K) A v := by
  rw [rigidCopy_eq, rigidCopy_eq, ← Homeomorph.image_interior]

lemma interior_rigidCopy_squeeze {K S : Set E3} (h1 : interior K ⊆ S) (h2 : S ⊆ K)
    (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    interior (rigidCopy S A v) = interior (rigidCopy K A v) := by
  have hS : interior S = interior K :=
    le_antisymm (interior_mono h2) (interior_maximal h1 isOpen_interior)
  rw [interior_rigidCopy, interior_rigidCopy, hS]

lemma convex_rigidCopy {K : Set E3} (hK : Convex ℝ K) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    Convex ℝ (rigidCopy K A v) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  show A (a • x + b • y) + v = a • (A x + v) + b • (A y + v)
  calc A (a • x + b • y) + v = a • A x + b • A y + (a + b) • v := by
        rw [hab, one_smul, map_add, map_smul, map_smul]
    _ = a • (A x + v) + b • (A y + v) := by
        simp only [add_smul, smul_add]; abel

lemma packing_countable {K : Set E3} (hK : (interior K).Nonempty)
    {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)} (hP : IsPacking K P) : P.Countable := by
  have hd : P.PairwiseDisjoint
      (fun p : (E3 ≃ₗᵢ[ℝ] E3) × E3 => interior (rigidCopy K p.1 p.2)) := hP.2
  refine hd.countable_of_isOpen (fun p _ => isOpen_interior) (fun p _ => ?_)
  show (interior (rigidCopy K p.1 p.2)).Nonempty
  rw [interior_rigidCopy]
  exact Set.Nonempty.image (fun x => p.1 x + p.2) hK

lemma upperDensity_mono_ae {U V N : Set E3} (hUV : U ⊆ V ∪ N)
    (hN : MeasureTheory.volume N = 0) :
    upperDensity U ≤ upperDensity V := by
  unfold upperDensity
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun R => ?_)
  have h : MeasureTheory.volume (U ∩ Metric.ball (0:E3) R)
      ≤ MeasureTheory.volume (V ∩ Metric.ball (0:E3) R) := by
    calc MeasureTheory.volume (U ∩ Metric.ball (0:E3) R)
        ≤ MeasureTheory.volume ((V ∩ Metric.ball (0:E3) R) ∪ N) := by
          apply MeasureTheory.measure_mono
          rintro x ⟨hxU, hxB⟩
          rcases hUV hxU with h | h
          · exact Or.inl ⟨h, hxB⟩
          · exact Or.inr h
      _ ≤ MeasureTheory.volume (V ∩ Metric.ball (0:E3) R) + MeasureTheory.volume N :=
          MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume (V ∩ Metric.ball (0:E3) R) := by rw [hN, add_zero]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  gcongr

lemma density_le {K S : Set E3} (hK : IsConvexBody K) (h1 : interior K ⊆ S) (h2 : S ⊆ K)
    {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)} (hP : IsPacking K P) :
    upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2)
      ≤ upperDensity (⋃ p ∈ P, rigidCopy S p.1 p.2) := by
  have hPc : P.Countable := packing_countable hK.2.2 hP
  refine upperDensity_mono_ae (N := ⋃ p ∈ P, frontier (rigidCopy K p.1 p.2)) ?_ ?_
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    by_cases hxi : x ∈ interior (rigidCopy K p.1 p.2)
    · left
      rw [← interior_rigidCopy_squeeze h1 h2] at hxi
      exact Set.mem_biUnion hp (interior_subset hxi)
    · right
      refine Set.mem_biUnion hp ?_
      show x ∈ closure (rigidCopy K p.1 p.2) \ interior (rigidCopy K p.1 p.2)
      exact ⟨subset_closure hxp, hxi⟩
  · rw [MeasureTheory.measure_biUnion_null_iff hPc]
    intro p _
    exact (convex_rigidCopy hK.1 p.1 p.2).addHaar_frontier _

lemma packingDensity_squeeze {K S : Set E3} (hK : IsConvexBody K)
    (h1 : interior K ⊆ S) (h2 : S ⊆ K) :
    packingDensity K ≤ packingDensity S := by
  unfold packingDensity
  refine iSup₂_le fun P hP => ?_
  have hPS : IsPacking S P := by
    refine ⟨hP.1, ?_⟩
    intro p hp q hq hpq
    rw [interior_rigidCopy_squeeze h1 h2, interior_rigidCopy_squeeze h1 h2]
    exact hP.2 hp hq hpq
  exact le_iSup₂_of_le P hPS (density_le hK h1 h2 hP)

theorem main : Hypothesis → Result := by
  rintro h S ⟨K, hK, h1, h2⟩
  exact (h K hK).trans (packingDensity_squeeze hK h1 h2)

theorem reverse : Result → Hypothesis := by
  intro h K hK
  exact h K ⟨K, hK, interior_subset, Set.Subset.rfl⟩
