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
open CategoryTheory

/-- A closed connected string 24-manifold with the two prescribed genera and a smooth Monster
action that is invisible to rational functorial invariants of dimension below 70, has no
orbit of size 2 to 70, and for which the two genus densities differ off any countable family
of orbits. -/
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      IsMonster G ∧
      (∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) ∧
      (∀ g : G, g ≠ 1 → ∃ p : M, g • p ≠ p) ∧
      (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
        (v : (p : M) → Fin 24 → TangentSpace I24 p),
        ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
          ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
        Function.Injective f ∧
        IsOrientedFrame f v ∧
        ahatGenus f v = 1 ∧
        ahatGenusTwisted f v = 0 ∧
        ∀ C : Set M, C.Countable →
          ∃ p : M, (∀ c ∈ C, p ∉ MulAction.orbit G c) ∧
            topCoeff (ahatForm f v p) ≠ topCoeff (ahatForm f v p * chForm f v p)) ∧
      (∀ p : M, (∀ g : G, g • p = p) ∨ 71 ≤ Nat.card (MulAction.orbit G p)) ∧
      ∃ a : G → C(M, M), (∀ g p, a g p = g • p) ∧
        ∀ H : TopCat.{0} ⥤ ModuleCat.{0} ℚ,
          Module.Finite ℚ (H.obj (TopCat.of M)) →
          Module.finrank ℚ (H.obj (TopCat.of M)) < 70 →
          ∀ g : G, H.map (TopCat.ofHom (a g)) = 𝟙 (H.obj (TopCat.of M))

-- @@ Proof
open CategoryTheory

lemma monster_trivial {G : Type} [Group G] (hG : IsMonster G) {K : Type} [Monoid K]
    (φ : G →* K) (h : ∀ x : G, x ^ 71 = 1 → φ x = 1) (g : G) : φ g = 1 := by
  obtain ⟨hf, hs, hc⟩ := hG
  haveI : Finite G := hf
  haveI : IsSimpleGroup G := hs
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have hd : 71 ∣ Nat.card G := by
    rw [hc]
    unfold monsterOrder
    exact dvd_mul_left 71 _
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 71 hd
  have hp : x ^ 71 = 1 := by
    rw [← hx]
    exact pow_orderOf_eq_one x
  have hn : φ.ker.Normal := inferInstance
  rcases hn.eq_bot_or_eq_top with hb | ht
  · exfalso
    have hm : x ∈ φ.ker := by
      rw [MonoidHom.mem_ker]
      exact h x hp
    rw [hb, Subgroup.mem_bot] at hm
    rw [hm, orderOf_one] at hx
    exact absurd hx (by norm_num)
  · have hm : g ∈ φ.ker := by
      rw [ht]
      exact Subgroup.mem_top g
    rwa [MonoidHom.mem_ker] at hm

lemma end_trivial {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (hV : Module.finrank ℚ V < 70) (T : Module.End ℚ V) (hT : T ^ 71 = 1) : T = 1 := by
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have h1 : minpoly ℚ T ∣ Polynomial.cyclotomic 71 ℚ * (Polynomial.X - 1) := by
    rw [Polynomial.cyclotomic_prime_mul_X_sub_one]
    apply minpoly.dvd
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, hT, sub_self]
  have hirr : Irreducible (Polynomial.cyclotomic 71 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hnd : ¬ Polynomial.cyclotomic 71 ℚ ∣ minpoly ℚ T := by
    intro hd
    have hd' : Polynomial.cyclotomic 71 ℚ ∣ LinearMap.charpoly T :=
      hd.trans (LinearMap.minpoly_dvd_charpoly T)
    have h2 := Polynomial.natDegree_le_of_dvd hd' (LinearMap.charpoly_monic T).ne_zero
    have h3 : (Polynomial.cyclotomic 71 ℚ).natDegree = 71 - 1 := by
      rw [Polynomial.natDegree_cyclotomic]
      exact Nat.totient_prime (by norm_num)
    have h4 : (LinearMap.charpoly T).natDegree = Module.finrank ℚ V :=
      LinearMap.charpoly_natDegree T
    omega
  have hco : IsCoprime (Polynomial.cyclotomic 71 ℚ) (minpoly ℚ T) :=
    (Irreducible.coprime_iff_not_dvd hirr).2 hnd
  have h6 : minpoly ℚ T ∣ (Polynomial.X - 1 : Polynomial ℚ) :=
    hco.symm.dvd_of_dvd_mul_left h1
  obtain ⟨q, hq⟩ := h6
  have h7 : Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℚ) = 0 := by
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  simp only [map_sub, Polynomial.aeval_X, map_one] at h7
  exact sub_eq_zero.1 h7

lemma perm_trivial {X : Type} [Finite X] (hX : Nat.card X < 71) (σ : Equiv.Perm X)
    (hσ : σ ^ 71 = 1) : σ = 1 := by
  classical
  haveI : Fintype X := Fintype.ofFinite X
  have hp : Nat.Prime 71 := by norm_num
  have h1 : orderOf σ ∣ 71 := orderOf_dvd_of_pow_eq_one hσ
  rcases (Nat.dvd_prime hp).1 h1 with h | h
  · exact orderOf_eq_one_iff.1 h
  · exfalso
    have h2 : orderOf σ ∣ Fintype.card (Equiv.Perm X) := orderOf_dvd_card
    rw [h, Fintype.card_perm] at h2
    have h3 : 71 ≤ Fintype.card X := (Nat.Prime.dvd_factorial hp).1 h2
    rw [Nat.card_eq_fintype_card] at hX
    omega

lemma area_null {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))} (hS : S.Countable) :
    area24 N S = 0 := by
  have hpos : (0 : ℝ) < 24 := by norm_num
  have hna : MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.hausdorffMeasure (24 : ℝ) :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff _ hpos
  have h0 : (MeasureTheory.Measure.hausdorffMeasure (24 : ℝ) :
      MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))) S = 0 := hS.measure_zero _
  unfold area24
  rw [MeasureTheory.Measure.smul_apply, h0, smul_zero]

lemma comap_null {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
    [BorelSpace M] {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (hf : Function.Injective f)
    {D : Set M} (hD : D.Countable) :
    MeasureTheory.Measure.comap f (area24 N) D = 0 := by
  by_cases hm : ∀ s : Set M, MeasurableSet s →
      MeasureTheory.NullMeasurableSet (f '' s) (area24 N)
  · rw [MeasureTheory.Measure.comap_apply₀ f _ hf hm hD.measurableSet.nullMeasurableSet]
    exact area_null (hD.image f)
  · have h0 : MeasureTheory.Measure.comap f (area24 N) = 0 := by
      unfold MeasureTheory.Measure.comap
      exact dif_neg (fun h => hm h.2)
    rw [h0]
    simp

lemma integrate_congr {M : Type} [TopologicalSpace M] [ChartedSpace E24 M] [T2Space M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (hf : Function.Injective f)
    (ω η : M → Gr) (D : Set M) (hD : D.Countable)
    (h : ∀ p, p ∉ D → topCoeff (ω p) = topCoeff (η p)) :
    integrateForm f ω = integrateForm f η := by
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  have hz : MeasureTheory.Measure.comap f (area24 N) D = 0 := comap_null f hf hD
  have hz' := MeasureTheory.compl_mem_ae_iff.2 hz
  unfold integrateForm
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hz'] with p hp
  exact h p hp

/-- The linear action induced by a functor. -/
def repHom {M G : Type} [TopologicalSpace M] [Group G] [MulAction G M]
    (a : G → C(M, M)) (ha : ∀ g p, a g p = g • p) (H : TopCat.{0} ⥤ ModuleCat.{0} ℚ) :
    G →* Module.End ℚ (H.obj (TopCat.of M)) where
  toFun g := (H.map (TopCat.ofHom (a g))).hom
  map_one' := by
    have h1 : a 1 = ContinuousMap.id M :=
      ContinuousMap.ext fun p => (ha 1 p).trans (one_smul G p)
    have h2 : TopCat.ofHom (a 1) = 𝟙 (TopCat.of M) := by
      rw [h1]
      rfl
    have h3 : H.map (TopCat.ofHom (a 1)) = 𝟙 (H.obj (TopCat.of M)) := by
      rw [h2]
      exact H.map_id _
    exact congrArg ModuleCat.Hom.hom h3
  map_mul' g h := by
    have h1 : a (g * h) = (a g).comp (a h) :=
      ContinuousMap.ext fun p =>
        (ha (g * h) p).trans ((mul_smul g h p).trans
          ((congrArg (fun q => g • q) (ha h p)).symm.trans (ha g (a h p)).symm))
    have h2 : TopCat.ofHom (a (g * h)) = TopCat.ofHom (a h) ≫ TopCat.ofHom (a g) := by
      rw [h1]
      rfl
    have h3 : H.map (TopCat.ofHom (a (g * h))) =
        H.map (TopCat.ofHom (a h)) ≫ H.map (TopCat.ofHom (a g)) := by
      rw [h2]
      exact H.map_comp _ _
    exact congrArg ModuleCat.Hom.hom h3

lemma pow_map_one {G K : Type} [Group G] [Monoid K] (φ : G →* K) (x : G)
    (hx : x ^ 71 = 1) : φ x ^ 71 = 1 := by
  rw [← map_pow, hx, map_one]

lemma orbit_bound {M G : Type} [Group G] [MulAction G M] (hG : IsMonster G) (p : M) :
    (∀ g : G, g • p = p) ∨ 71 ≤ Nat.card (MulAction.orbit G p) := by
  by_cases hc : 71 ≤ Nat.card (MulAction.orbit G p)
  · exact Or.inr hc
  · left
    haveI : Finite G := hG.1
    haveI : Finite (MulAction.orbit G p) :=
      (Set.finite_range (fun g : G => g • p)).to_subtype
    intro g
    have h1 : MulAction.toPermHom G (MulAction.orbit G p) g = 1 :=
      monster_trivial hG _
        (fun x hx => perm_trivial (not_le.1 hc) _ (pow_map_one _ x hx)) g
    have h2 := DFunLike.congr_fun h1
      (⟨p, MulAction.mem_orbit_self p⟩ : MulAction.orbit G p)
    have h3 := congrArg Subtype.val h2
    exact h3

theorem main : Hypothesis → Result := by
  intro hyp
  obtain ⟨M, iT, iC, iM, iM1, iT2, iCp, iCn, hS, ⟨N, f, v, hf, hi, ho, h1, h2⟩,
    G, iG, iA, hG, hF, hs⟩ := hyp
  refine ⟨M, iT, iC, iM, iM1, iT2, iCp, iCn, hS, G, iG, iA, hG, hs, ?_,
    ⟨N, f, v, hf, hi, ho, h1, h2, ?_⟩, fun p => orbit_bound hG p,
    fun g => ⟨fun p => g • p, (hs g).continuous⟩, fun _ _ => rfl, ?_⟩
  · intro g hg
    by_contra hc
    apply hg
    apply hF.eq_of_smul_eq_smul
    intro p
    rw [one_smul]
    exact Classical.not_not.1 (fun hn => hc ⟨p, hn⟩)
  · intro C hC
    by_contra hc
    haveI : Finite G := hG.1
    have hD : ((fun x : G × M => x.1 • x.2) '' ((Set.univ : Set G) ×ˢ C)).Countable :=
      ((Set.countable_univ).prod hC).image _
    have key : integrateForm f (fun p => ahatForm f v p) =
        integrateForm f (fun p => ahatForm f v p * chForm f v p) := by
      refine integrate_congr f hi _ _ _ hD ?_
      intro p hp
      by_contra hne
      refine hc ⟨p, ?_, hne⟩
      intro c hcC hm
      obtain ⟨g, hg⟩ := hm
      exact hp ⟨(g, c), ⟨Set.mem_univ _, hcC⟩, hg⟩
    have h10 : (1 : ℝ) = 0 := h1.symm.trans (key.trans h2)
    exact one_ne_zero h10
  · intro H hfin hlt g
    haveI := hfin
    have hφ := monster_trivial hG
      (repHom (fun g : G => (⟨fun p => g • p, (hs g).continuous⟩ : C(M, M)))
        (fun _ _ => rfl) H)
      (fun x hx => end_trivial hlt _ (pow_map_one _ x hx)) g
    exact ModuleCat.hom_ext hφ
