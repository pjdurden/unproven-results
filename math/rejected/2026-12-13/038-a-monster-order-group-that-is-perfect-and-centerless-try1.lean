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
/-- There is a finite perfect group with trivial center whose order is that of the Monster. -/
def Result : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = monsterOrder ∧
    commutator G = ⊤ ∧ Subgroup.center G = ⊥

-- @@ Proof
lemma monsterOrder_not_prime : ¬ (monsterOrder).Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd 2 (by norm_num [monsterOrder]) with h2 | h2
  · norm_num at h2
  · norm_num [monsterOrder] at h2

lemma not_comm_of_monster {G : Type} [Group G] (h : IsMonster G) :
    ¬ ∀ a b : G, a * b = b * a := by
  intro hcomm
  obtain ⟨hfin, hsimple, hcard⟩ := h
  have := hfin
  have := hsimple
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  rw [hcard] at hp
  exact monsterOrder_not_prime hp

lemma monster_perfect_centerless {G : Type} [Group G] (hG : IsMonster G) :
    commutator G = ⊤ ∧ Subgroup.center G = ⊥ := by
  have hnc := not_comm_of_monster hG
  obtain ⟨_, hsimple, _⟩ := hG
  have := hsimple
  refine ⟨?_, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
    · exfalso
      apply hnc
      intro a b
      have hle : (⊤ : Subgroup G) ≤ Subgroup.centralizer ((⊤ : Subgroup G) : Set G) :=
        Subgroup.commutator_eq_bot_iff_le_centralizer.mp (by rw [← commutator_def]; exact h)
      have ha := hle (Subgroup.mem_top a)
      rw [Subgroup.mem_centralizer_iff] at ha
      exact (ha b (Subgroup.mem_top b)).symm
    · exact h
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
    · exact h
    · exfalso
      apply hnc
      intro a b
      have hb : b ∈ Subgroup.center G := by
        rw [h]
        exact Subgroup.mem_top b
      exact Subgroup.mem_center_iff.mp hb a

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  obtain ⟨M, _, _, _, _, _, _, _, _hstr, _hemb, hrest⟩ := hyp
  obtain ⟨G, instG, _, hG, _, _⟩ := hrest
  have hpc := @monster_perfect_centerless G instG hG
  exact ⟨G, instG, hG.1, hG.2.2, hpc.1, hpc.2⟩
