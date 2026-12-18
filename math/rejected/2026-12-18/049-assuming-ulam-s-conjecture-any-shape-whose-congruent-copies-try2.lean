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
/-- `S` assembles into `K`: some packing by congruent copies of `S` has union exactly `K`. -/
def AssemblesInto (S K : Set E3) : Prop :=
  ∃ Q : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking S Q ∧ (⋃ q ∈ Q, rigidCopy S q.1 q.2) = K

/-- Any shape whose congruent copies assemble exactly into some convex body
packs at least as densely as the unit ball. -/
def Result : Prop :=
  ∀ S K : Set E3, IsConvexBody K → AssemblesInto S K →
    packingDensity (Metric.closedBall (0 : E3) 1) ≤ packingDensity S

-- @@ Proof
def compPair (p q : (E3 ≃ₗᵢ[ℝ] E3) × E3) : (E3 ≃ₗᵢ[ℝ] E3) × E3 :=
  (q.1.trans p.1, p.1 q.2 + p.2)

lemma rigidCopy_comp (S : Set E3) (A B : E3 ≃ₗᵢ[ℝ] E3) (v w : E3) :
    rigidCopy S (A.trans B) (B w + v) = rigidCopy (rigidCopy S A w) B v := by
  unfold rigidCopy
  rw [Set.image_image]
  congr 1
  funext x
  simp only [LinearIsometryEquiv.trans_apply, map_add]
  abel

lemma rigidCopy_compPair (S : Set E3) (p q : (E3 ≃ₗᵢ[ℝ] E3) × E3) :
    rigidCopy S (compPair p q).1 (compPair p q).2 =
      rigidCopy (rigidCopy S q.1 q.2) p.1 p.2 :=
  rigidCopy_comp S q.1 p.1 p.2 q.2

lemma rigidCopy_mono {S T : Set E3} (h : S ⊆ T) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    rigidCopy S A v ⊆ rigidCopy T A v := Set.image_mono h

lemma det_trans (A B : E3 ≃ₗᵢ[ℝ] E3) :
    LinearMap.det ((A.trans B).toLinearEquiv : E3 →ₗ[ℝ] E3) =
      LinearMap.det (B.toLinearEquiv : E3 →ₗ[ℝ] E3) *
        LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
  have h : ((A.trans B).toLinearEquiv : E3 →ₗ[ℝ] E3) =
      (B.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ (A.toLinearEquiv : E3 →ₗ[ℝ] E3) :=
    LinearMap.ext fun x => rfl
  rw [h, LinearMap.det_comp]

lemma disjoint_interior_rigidCopy {S T : Set E3} (B : E3 ≃ₗᵢ[ℝ] E3) (v : E3)
    (h : Disjoint (interior S) (interior T)) :
    Disjoint (interior (rigidCopy S B v)) (interior (rigidCopy T B v)) := by
  let f : E3 ≃ₜ E3 := B.toHomeomorph.trans (Homeomorph.addRight v)
  have hf : ∀ U : Set E3, rigidCopy U B v = f '' U := fun U => by
    first
    | rfl
    | (ext y; simp [rigidCopy, f])
  rw [hf, hf, ← f.image_interior, ← f.image_interior]
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hyx : y = x := f.injective hxy
  subst hyx
  exact Set.disjoint_left.mp h hx hy

lemma packingDensity_le_of_assembles {S K : Set E3} (hSK : AssemblesInto S K) :
    packingDensity K ≤ packingDensity S := by
  obtain ⟨Q, ⟨hQdet, hQdisj⟩, hQK⟩ := hSK
  have hsub : ∀ q ∈ Q, rigidCopy S q.1 q.2 ⊆ K := by
    intro q hq y hy
    rw [← hQK]
    exact Set.mem_biUnion hq hy
  unfold packingDensity
  refine iSup₂_le fun P hP => ?_
  obtain ⟨hPdet, hPdisj⟩ := hP
  have hpack : IsPacking S (Set.image2 compPair P Q) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, q, hq, rfl⟩
      show LinearMap.det ((q.1.trans p.1).toLinearEquiv : E3 →ₗ[ℝ] E3) = 1
      rw [det_trans, hPdet p hp, hQdet q hq, one_mul]
    · rintro _ ⟨p, hp, q, hq, rfl⟩ _ ⟨p', hp', q', hq', rfl⟩ hne
      show Disjoint (interior (rigidCopy S (compPair p q).1 (compPair p q).2))
        (interior (rigidCopy S (compPair p' q').1 (compPair p' q').2))
      rw [rigidCopy_compPair, rigidCopy_compPair]
      by_cases hpp : p = p'
      · subst hpp
        have hqq : q ≠ q' := by
          rintro rfl
          exact hne rfl
        exact disjoint_interior_rigidCopy p.1 p.2 (hQdisj hq hq' hqq)
      · exact Disjoint.mono
          (interior_mono (rigidCopy_mono (hsub q hq) p.1 p.2))
          (interior_mono (rigidCopy_mono (hsub q' hq') p'.1 p'.2))
          (hPdisj hp hp' hpp)
  have hunion : (⋃ x ∈ Set.image2 compPair P Q, rigidCopy S x.1 x.2) =
      ⋃ p ∈ P, rigidCopy K p.1 p.2 := by
    ext y
    simp only [Set.mem_iUnion₂]
    constructor
    · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, hy⟩
      rw [rigidCopy_compPair] at hy
      exact ⟨p, hp, rigidCopy_mono (hsub q hq) p.1 p.2 hy⟩
    · rintro ⟨p, hp, hy⟩
      rw [← hQK] at hy
      simp only [rigidCopy] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      refine ⟨compPair p q, Set.mem_image2_of_mem hp hq, ?_⟩
      rw [rigidCopy_compPair]
      exact Set.mem_image_of_mem _ hxq
  rw [← hunion]
  exact le_iSup₂_of_le (Set.image2 compPair P Q) hpack le_rfl

theorem main : Hypothesis → Result := by
  intro hH S K hK hSK
  exact (hH K hK).trans (packingDensity_le_of_assembles hSK)

theorem reverse : Result → Hypothesis := by
  intro hR K hK
  refine hR K K hK ⟨{(LinearIsometryEquiv.refl ℝ E3, 0)}, ⟨?_, Set.pairwise_singleton _ _⟩, ?_⟩
  · intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    have h : ((LinearIsometryEquiv.refl ℝ E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = LinearMap.id :=
      LinearMap.ext fun x => rfl
    show LinearMap.det ((LinearIsometryEquiv.refl ℝ E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = 1
    rw [h, LinearMap.det_id]
  · rw [Set.biUnion_singleton]
    ext y
    simp [rigidCopy]
