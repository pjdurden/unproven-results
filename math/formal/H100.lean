/-- Euclidean model space. -/
abbrev Eu (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The group of `C^r` diffeomorphisms of `M`, for `r` in `{0, 1, 2, ..., ∞}`. -/
abbrev DiffR (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] (r : ℕ∞) : Type :=
  Diffeomorph (modelWithCornersSelf ℝ (Eu n)) (modelWithCornersSelf ℝ (Eu n)) M M
    (r : WithTop ℕ∞)

/-- The `C^r` self-maps of `M`, not necessarily invertible. -/
abbrev MapR (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] (r : ℕ∞) : Type :=
  {g : M → M // ContMDiff (modelWithCornersSelf ℝ (Eu n)) (modelWithCornersSelf ℝ (Eu n))
    (r : WithTop ℕ∞) g}

/-- The expression of a self-map of `M` in the preferred charts at `x` and `y`. -/
def localRep (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (x y : M) (g : M → M) : Eu n → Eu n :=
  fun v => chartAt (Eu n) y (g ((chartAt (Eu n) x).symm v))

/-- Maps `g` sending the compact set `K` into the chart domain at `y`, with the `k`-th
derivative in charts uniformly close to that of `f` on `K`. -/
def CloseOn (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (f : M → M) (x y : M) (K : Set M) (k : ℕ) (ε : ℝ) (g : M → M) : Prop :=
  (∀ z ∈ K, g z ∈ (chartAt (Eu n) y).source) ∧
    ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (localRep n x y g) (chartAt (Eu n) x z)
        - iteratedFDeriv ℝ k (localRep n x y f) (chartAt (Eu n) x z)‖ < ε

/-- The `C^r` topology on the diffeomorphisms of a compact manifold. -/
def crTopology (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] (r : ℕ∞) :
    TopologicalSpace (DiffR n M r) :=
  TopologicalSpace.generateFrom
    {U | ∃ (f : DiffR n M r) (x y : M) (K : Set M) (k : ℕ) (ε : ℝ),
      IsCompact K ∧ K ⊆ (chartAt (Eu n) x).source ∧
      (∀ z ∈ K, f z ∈ (chartAt (Eu n) y).source) ∧
      (k : ℕ∞) ≤ r ∧ 0 < ε ∧
      U = {g : DiffR n M r | CloseOn n (fun p : M => f p) x y K k ε (fun p : M => g p)}}

/-- The `C^r` topology on the `C^r` self-maps of a compact manifold. -/
def crMapTopology (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] (r : ℕ∞) :
    TopologicalSpace (MapR n M r) :=
  TopologicalSpace.generateFrom
    {U | ∃ (f : MapR n M r) (x y : M) (K : Set M) (k : ℕ) (ε : ℝ),
      IsCompact K ∧ K ⊆ (chartAt (Eu n) x).source ∧
      (∀ z ∈ K, f.1 z ∈ (chartAt (Eu n) y).source) ∧
      (k : ℕ∞) ≤ r ∧ 0 < ε ∧
      U = {g : MapR n M r | CloseOn n f.1 x y K k ε g.1}}

/-- The expression of a vector field in the preferred chart at `x`: its push-forward by
the derivative of the chart. -/
def vfRep (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (x : M) (X : ∀ p : M, TangentSpace (modelWithCornersSelf ℝ (Eu n)) p) : Eu n → Eu n :=
  fun v =>
    mfderiv (modelWithCornersSelf ℝ (Eu n)) (modelWithCornersSelf ℝ (Eu n))
      (fun q : M => chartAt (Eu n) x q) ((chartAt (Eu n) x).symm v)
      (X ((chartAt (Eu n) x).symm v))

/-- The `C^r` vector fields on `M`. -/
structure VecR (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (r : ℕ∞) : Type where
  /-- The underlying section of the tangent bundle. -/
  toField : ∀ p : M, TangentSpace (modelWithCornersSelf ℝ (Eu n)) p
  /-- It is of class `C^r` in every preferred chart. -/
  smooth : ∀ x : M, ContDiffOn ℝ (r : WithTop ℕ∞) (vfRep n x toField) (chartAt (Eu n) x).target

/-- The `C^r` topology on the vector fields of a compact manifold. -/
def crVecTopology (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] (r : ℕ∞) :
    TopologicalSpace (VecR n M r) :=
  TopologicalSpace.generateFrom
    {U | ∃ (X : VecR n M r) (x : M) (K : Set M) (k : ℕ) (ε : ℝ),
      IsCompact K ∧ K ⊆ (chartAt (Eu n) x).source ∧
      (k : ℕ∞) ≤ r ∧ 0 < ε ∧
      U = {Y : VecR n M r | ∀ z ∈ K,
        ‖iteratedFDeriv ℝ k (vfRep n x Y.toField) (chartAt (Eu n) x z)
          - iteratedFDeriv ℝ k (vfRep n x X.toField) (chartAt (Eu n) x z)‖ < ε}}

/-- Sets of zero Lebesgue measure on a manifold, tested in charts. -/
def LebesgueNull (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (S : Set M) : Prop :=
  ∀ x : M, MeasureTheory.volume
    ((fun p => chartAt (Eu n) x p) '' (S ∩ (chartAt (Eu n) x).source)) = 0

/-- The omega-limit set of a point: accumulation points of its future orbit. -/
def omegaSet {M : Type} [TopologicalSpace M] (f : M → M) (x : M) : Set M :=
  {y | MapClusterPt y Filter.atTop (fun m : ℕ => f^[m] x)}

/-- Basin of attraction: points whose omega-limit set is contained in `A`. -/
def basin {M : Type} [TopologicalSpace M] (f : M → M) (A : Set M) : Set M :=
  {x | omegaSet f x ⊆ A}

/-- Attractor: a nonempty compact invariant transitive set whose basin has positive
Lebesgue measure. -/
def IsPalisAttractor (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (f : M → M) (A : Set M) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ f '' A = A ∧
  (∃ x ∈ A, A ⊆ closure (Set.range (fun m : ℕ => f^[m] x))) ∧
  ¬ LebesgueNull n (basin f A)

/-- Finitely many attractors whose basins cover Lebesgue-almost all of the manifold. -/
def FiniteAttractors (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (f : M → M) : Prop :=
  ∃ F : Set (Set M), F.Finite ∧ (∀ A ∈ F, IsPalisAttractor n f A) ∧
    LebesgueNull n {x : M | ∀ A ∈ F, x ∉ basin f A}

/-- `φ` is the global flow of the vector field `X`. -/
def IsFlowOf (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (X : ∀ p : M, TangentSpace (modelWithCornersSelf ℝ (Eu n)) p) (φ : ℝ → M → M) : Prop :=
  ∀ p : M, φ 0 p = p ∧ IsMIntegralCurve (fun t : ℝ => φ t p) X

/-- Basin of attraction for a flow: points whose omega-limit set is contained in `A`. -/
def flowBasin {M : Type} [TopologicalSpace M] (φ : ℝ → M → M) (A : Set M) : Set M :=
  {x | ∀ y : M, MapClusterPt y Filter.atTop (fun t : ℝ => φ t x) → y ∈ A}

/-- Attractor of a flow: a nonempty compact invariant transitive set whose basin has
positive Lebesgue measure. -/
def IsFlowAttractor (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (φ : ℝ → M → M) (A : Set M) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ (∀ t : ℝ, φ t '' A = A) ∧
  (∃ x ∈ A, A ⊆ closure ((fun t : ℝ => φ t x) '' Set.Ici (0 : ℝ))) ∧
  ¬ LebesgueNull n (flowBasin φ A)

/-- Finitely many attractors of the flow whose basins cover almost all of the manifold. -/
def FlowFiniteAttractors (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (φ : ℝ → M → M) : Prop :=
  ∃ F : Set (Set M), F.Finite ∧ (∀ A ∈ F, IsFlowAttractor n φ A) ∧
    LebesgueNull n {x : M | ∀ A ∈ F, x ∉ flowBasin φ A}

/-- Palis global finitude conjecture: on every closed manifold and for every `r ≥ 1`
(including `∞`), the systems with finitely many attractors whose basins cover almost all
of the manifold are `C^r` dense among diffeomorphisms, among (possibly noninvertible)
self-maps, and among flows, i.e. vector fields. -/
def Hypothesis : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold (modelWithCornersSelf ℝ (Eu n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [CompactSpace M] [T2Space M] (r : ℕ∞), 1 ≤ r →
    (@Dense (DiffR n M r) (crTopology n M r)
      {f : DiffR n M r | FiniteAttractors n (fun p : M => f p)}) ∧
    (@Dense (MapR n M r) (crMapTopology n M r)
      {f : MapR n M r | FiniteAttractors n f.1}) ∧
    (@Dense (VecR n M r) (crVecTopology n M r)
      {X : VecR n M r | ∃ φ : ℝ → M → M,
        IsFlowOf n X.toField φ ∧ FlowFiniteAttractors n φ})