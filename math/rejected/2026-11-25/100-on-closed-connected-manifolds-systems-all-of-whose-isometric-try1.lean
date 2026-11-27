-- @@ Hyp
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

-- @@ Stmt
/-- Every continuous factor of `f` that is an isometry of a metric space is minimal:
each forward orbit is dense in the image of the factor map. -/
def IsometricFactorsMinimal {M : Type} [TopologicalSpace M] (f : M → M) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (g : Y → Y) (pr : M → Y),
    Isometry g → Continuous pr → (∀ x, pr (f x) = g (pr x)) →
    ∀ x y : M, pr y ∈ closure (Set.range (fun m : ℕ => g^[m] (pr x)))

/-- Every continuous factor of `φ` that is an isometric flow on a metric space is minimal:
each forward orbit is dense in the image of the factor map. -/
def FlowIsometricFactorsMinimal {M : Type} [TopologicalSpace M] (φ : ℝ → M → M) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (g : ℝ → Y → Y) (pr : M → Y),
    (∀ t, Isometry (g t)) → (∀ s t y, g (s + t) y = g s (g t y)) →
    Continuous pr → (∀ t x, pr (φ t x) = g t (pr x)) →
    ∀ x y : M, pr y ∈ closure ((fun t : ℝ => g t (pr x)) '' Set.Ici (0 : ℝ))

/-- On closed connected manifolds, systems all of whose isometric factors are minimal are
`C^r` dense among diffeomorphisms, self-maps and vector fields. -/
def Result : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold (modelWithCornersSelf ℝ (Eu n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] (r : ℕ∞), 1 ≤ r →
    (@Dense (DiffR n M r) (crTopology n M r)
      {f : DiffR n M r | IsometricFactorsMinimal (fun p : M => f p)}) ∧
    (@Dense (MapR n M r) (crMapTopology n M r)
      {f : MapR n M r | IsometricFactorsMinimal f.1}) ∧
    (@Dense (VecR n M r) (crVecTopology n M r)
      {X : VecR n M r | ∃ φ : ℝ → M → M,
        IsFlowOf n X.toField φ ∧ FlowIsometricFactorsMinimal φ})

-- @@ Proof
lemma dense_mono' {α : Type} (t : TopologicalSpace α) {s u : Set α} (h : s ⊆ u)
    (hd : @Dense α t s) : @Dense α t u := Dense.mono h hd

lemma null_dense (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    {N : Set M} (hN : LebesgueNull n N) : Dense Nᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hW : IsOpen ((chartAt (Eu n) x).target ∩
      (chartAt (Eu n) x).symm ⁻¹' (interior N)) :=
    (chartAt (Eu n) x).isOpen_inter_preimage_symm isOpen_interior
  have hxs : x ∈ (chartAt (Eu n) x).source := mem_chart_source (Eu n) x
  have hWne : ((chartAt (Eu n) x).target ∩
      (chartAt (Eu n) x).symm ⁻¹' (interior N)).Nonempty := by
    refine ⟨chartAt (Eu n) x x, (chartAt (Eu n) x).map_source hxs, ?_⟩
    rw [Set.mem_preimage, (chartAt (Eu n) x).left_inv hxs]
    exact hx
  have hpos := hW.measure_pos MeasureTheory.volume hWne
  have hzero : MeasureTheory.volume ((chartAt (Eu n) x).target ∩
      (chartAt (Eu n) x).symm ⁻¹' (interior N)) = 0 := by
    refine MeasureTheory.measure_mono_null ?_ (hN x)
    intro v hv
    exact ⟨(chartAt (Eu n) x).symm v,
      ⟨interior_subset hv.2, (chartAt (Eu n) x).map_target hv.1⟩,
      (chartAt (Eu n) x).right_inv hv.1⟩
  exact hpos.ne' hzero

def OrbRel {M Y T : Type} [MetricSpace Y] (G : T → Y → Y) (pr : M → Y) (x y : M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : T, dist (G t (pr x)) (pr y) < ε

lemma orbRel_closed {M Y T : Type} [TopologicalSpace M] [MetricSpace Y]
    (G : T → Y → Y) (pr : M → Y) (hpr : Continuous pr) (x : M) :
    IsClosed {y : M | OrbRel G pr x y} := by
  have heq : {y : M | OrbRel G pr x y}
      = pr ⁻¹' closure (Set.range (fun t : T => G t (pr x))) := by
    ext y
    rw [Set.mem_preimage, Metric.mem_closure_range_iff]
    constructor
    · intro h ε hε
      have h' : OrbRel G pr x y := h
      obtain ⟨t, ht⟩ := h' ε hε
      exact ⟨t, lt_of_eq_of_lt (dist_comm _ _) ht⟩
    · intro h
      show OrbRel G pr x y
      intro ε hε
      obtain ⟨t, ht⟩ := h ε hε
      exact ⟨t, lt_of_eq_of_lt (dist_comm _ _) ht⟩
  rw [heq]
  exact isClosed_closure.preimage hpr

lemma core {M Y T : Type} [TopologicalSpace M] [ConnectedSpace M] [MetricSpace Y]
    [AddCommSemigroup T] [Preorder T]
    (hsub : ∀ m k : T, m ≤ k → ∃ j : T, k = j + m)
    (G : T → Y → Y) (pr : M → Y) (hpr : Continuous pr)
    (hiso : ∀ (t : T) (p q : Y), dist (G t p) (G t q) = dist p q)
    (hadd : ∀ (s t : T) (p : Y), G (s + t) p = G s (G t p))
    (om : M → Set M) (hne : ∀ x, (om x).Nonempty)
    (hcl : ∀ x z, z ∈ om x → ∀ ε : ℝ, 0 < ε → ∀ s : T,
      ∃ t : T, s ≤ t ∧ dist (G t (pr x)) (pr z) < ε)
    (s0 : T)
    (F : Set (Set M)) (hfin : F.Finite)
    (hF : ∀ A ∈ F, ∃ x0 : M, ∀ z ∈ A, OrbRel G pr x0 z)
    (hd : Dense {x : M | ∃ A ∈ F, om x ⊆ A}) (x y : M) : OrbRel G pr x y := by
  have hrec : ∀ (x : M) (m : T) (ε : ℝ), 0 < ε →
      ∃ k : T, dist (G k (G m (pr x))) (pr x) < ε := by
    intro x m ε hε
    obtain ⟨z, hz⟩ := hne x
    obtain ⟨a, _, ha⟩ := hcl x z hz (ε / 2) (by linarith) m
    obtain ⟨b, hb, hb'⟩ := hcl x z hz (ε / 2) (by linarith) (m + a)
    obtain ⟨k, hk⟩ := hsub _ _ hb
    refine ⟨k, ?_⟩
    have e1 : b = a + (k + m) := by
      rw [hk, ← add_assoc k m a, add_comm (k + m) a]
    have e : G b (pr x) = G a (G k (G m (pr x))) := by
      rw [e1, hadd a (k + m), hadd k m]
    rw [e] at hb'
    calc dist (G k (G m (pr x))) (pr x)
        = dist (G a (G k (G m (pr x)))) (G a (pr x)) := (hiso _ _ _).symm
      _ ≤ dist (G a (G k (G m (pr x)))) (pr z) + dist (G a (pr x)) (pr z) :=
          dist_triangle_right _ _ _
      _ < ε := by linarith
  have hsymm : ∀ u v : M, OrbRel G pr u v → OrbRel G pr v u := by
    intro u v h ε hε
    obtain ⟨m, hm⟩ := h (ε / 2) (by linarith)
    obtain ⟨k, hk⟩ := hrec u m (ε / 2) (by linarith)
    refine ⟨k, ?_⟩
    have h1 := hiso k (pr v) (G m (pr u))
    have h2 := dist_comm (pr v) (G m (pr u))
    have h3 := dist_triangle (G k (pr v)) (G k (G m (pr u))) (pr u)
    linarith
  have htr : ∀ u v w : M, OrbRel G pr u v → OrbRel G pr v w → OrbRel G pr u w := by
    intro u v w h h' ε hε
    obtain ⟨a, ha⟩ := h (ε / 2) (by linarith)
    obtain ⟨b, hb⟩ := h' (ε / 2) (by linarith)
    refine ⟨b + a, ?_⟩
    rw [hadd]
    have h1 := hiso b (G a (pr u)) (pr v)
    have h3 := dist_triangle (G b (G a (pr u))) (G b (pr v)) (pr w)
    linarith
  have hom : ∀ u z : M, z ∈ om u → OrbRel G pr u z := by
    intro u z hz ε hε
    obtain ⟨t, _, ht⟩ := hcl u z hz ε hε s0
    exact ⟨t, ht⟩
  have hF' : ∀ A : Set M, ∃ x0 : M, A ∈ F → ∀ z ∈ A, OrbRel G pr x0 z := by
    intro A
    by_cases hA : A ∈ F
    · obtain ⟨x0, h⟩ := hF A hA
      exact ⟨x0, fun _ => h⟩
    · exact ⟨x, fun h => absurd h hA⟩
  choose c hc using hF'
  have hcover : ∀ w : M, ∃ A, A ∈ F ∧ OrbRel G pr (c A) w := by
    intro w
    have hclosed : IsClosed (⋃ A ∈ F, {v : M | OrbRel G pr (c A) v}) :=
      hfin.isClosed_biUnion (fun A _ => orbRel_closed G pr hpr (c A))
    have hss : {x : M | ∃ A ∈ F, om x ⊆ A} ⊆ ⋃ A ∈ F, {v : M | OrbRel G pr (c A) v} := by
      rintro u ⟨A, hA, hu⟩
      obtain ⟨z, hz⟩ := hne u
      have h1 : OrbRel G pr u z := hom u z hz
      have h2 : OrbRel G pr (c A) z := hc A hA z (hu hz)
      have h3 : OrbRel G pr (c A) u := htr _ _ _ h2 (hsymm _ _ h1)
      exact Set.mem_iUnion₂.2 ⟨A, hA, h3⟩
    have hw : w ∈ ⋃ A ∈ F, {v : M | OrbRel G pr (c A) v} :=
      (hclosed.closure_subset_iff.2 hss) (hd w)
    obtain ⟨A, hA, h⟩ := Set.mem_iUnion₂.1 hw
    exact ⟨A, hA, h⟩
  have hcompl : {w : M | OrbRel G pr x w}ᶜ
      = ⋃ A ∈ {A : Set M | A ∈ F ∧ ¬ OrbRel G pr x (c A)},
          {v : M | OrbRel G pr (c A) v} := by
    ext w
    constructor
    · intro hw
      obtain ⟨A, hA, h⟩ := hcover w
      exact Set.mem_iUnion₂.2
        ⟨A, ⟨hA, fun h' => hw (htr _ _ _ h' h)⟩, h⟩
    · intro hw h'
      obtain ⟨A, hAn, h⟩ := Set.mem_iUnion₂.1 hw
      exact hAn.2 (htr _ _ _ h' (hsymm _ _ h))
  have hfin' : {A : Set M | A ∈ F ∧ ¬ OrbRel G pr x (c A)}.Finite :=
    hfin.subset (fun A h => h.1)
  have hopen : IsOpen {w : M | OrbRel G pr x w} := by
    rw [← isClosed_compl_iff, hcompl]
    exact hfin'.isClosed_biUnion (fun A _ => orbRel_closed G pr hpr (c A))
  have hclopen : IsClopen {w : M | OrbRel G pr x w} :=
    ⟨orbRel_closed G pr hpr x, hopen⟩
  have hnonempty : {w : M | OrbRel G pr x w}.Nonempty := by
    obtain ⟨z, hz⟩ := hne x
    exact ⟨z, hom x z hz⟩
  have huniv := hclopen.eq_univ hnonempty
  have hy : y ∈ {w : M | OrbRel G pr x w} := by
    rw [huniv]
    exact Set.mem_univ y
  exact hy

lemma semi_iter {M Y : Type} (f : M → M) (g : Y → Y) (pr : M → Y)
    (h : ∀ x, pr (f x) = g (pr x)) (m : ℕ) (x : M) :
    pr (f^[m] x) = g^[m] (pr x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

lemma iso_iter {Y : Type} [MetricSpace Y] (g : Y → Y) (hg : Isometry g) (m : ℕ) (p q : Y) :
    dist (g^[m] p) (g^[m] q) = dist p q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' g m p, Function.iterate_succ_apply' g m q,
      hg.dist_eq, ih]

lemma nbhd_pr {M Y : Type} [TopologicalSpace M] [MetricSpace Y] (pr : M → Y)
    (hpr : Continuous pr) (z : M) (ε : ℝ) (hε : 0 < ε) :
    pr ⁻¹' Metric.ball (pr z) ε ∈ nhds z :=
  hpr.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)

lemma map_case (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [CompactSpace M] [ConnectedSpace M] (f : M → M) (hf : FiniteAttractors n f) :
    IsometricFactorsMinimal f := by
  intro Y _ g pr hg hpr hsemi x y
  obtain ⟨F, hfin, hatt, hnull⟩ := hf
  have hne : ∀ x, (omegaSet f x).Nonempty := by
    intro x
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace
      (Filter.map (fun m : ℕ => f^[m] x) Filter.atTop)
    exact ⟨z, hz⟩
  have hcl : ∀ x z, z ∈ omegaSet f x → ∀ ε : ℝ, 0 < ε → ∀ s : ℕ,
      ∃ t : ℕ, s ≤ t ∧ dist (g^[t] (pr x)) (pr z) < ε := by
    intro x z hz ε hε s
    have hz' : MapClusterPt z Filter.atTop (fun m : ℕ => f^[m] x) := hz
    have hev : ∀ᶠ w in nhds z, dist (pr w) (pr z) < ε := nbhd_pr pr hpr z ε hε
    have hfr := hz'.frequently hev
    obtain ⟨t, ht, ht'⟩ := (Filter.frequently_atTop.1 hfr) s
    refine ⟨t, ht, ?_⟩
    rw [← semi_iter f g pr hsemi t x]
    exact ht'
  have hF : ∀ A ∈ F, ∃ x0 : M, ∀ z ∈ A, OrbRel (fun m : ℕ => g^[m]) pr x0 z := by
    intro A hA
    obtain ⟨_, _, _, ⟨x0, _, hx0⟩, _⟩ := hatt A hA
    refine ⟨x0, ?_⟩
    intro z hz ε hε
    obtain ⟨w, hw, m, hm⟩ :=
      mem_closure_iff_nhds.1 (hx0 hz) _ (nbhd_pr pr hpr z ε hε)
    have hm' : f^[m] x0 = w := hm
    refine ⟨m, ?_⟩
    show dist (g^[m] (pr x0)) (pr z) < ε
    rw [← semi_iter f g pr hsemi m x0, hm']
    exact hw
  have hd : Dense {x : M | ∃ A ∈ F, omegaSet f x ⊆ A} := by
    refine Dense.mono ?_ (null_dense n hnull)
    intro w hw
    by_contra hcon
    exact hw (fun A hA hb => hcon ⟨A, hA, hb⟩)
  have key : OrbRel (fun m : ℕ => g^[m]) pr x y :=
    core (T := ℕ) (fun m k h => ⟨k - m, by omega⟩) (fun m : ℕ => g^[m]) pr hpr
      (fun m p q => iso_iter g hg m p q)
      (fun s t p => Function.iterate_add_apply g s t p)
      (omegaSet f) hne hcl 0 F hfin hF hd x y
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨t, ht⟩ := key ε hε
  exact ⟨t, lt_of_eq_of_lt (dist_comm _ _) ht⟩

lemma flow_case (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [CompactSpace M] [ConnectedSpace M] (φ : ℝ → M → M) (hf : FlowFiniteAttractors n φ) :
    FlowIsometricFactorsMinimal φ := by
  intro Y _ g pr hg hgadd hpr hsemi x y
  obtain ⟨F, hfin, hatt, hnull⟩ := hf
  have hne : ∀ x : M,
      ({y : M | MapClusterPt y Filter.atTop (fun t : ℝ => φ t x)} : Set M).Nonempty := by
    intro x
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace
      (Filter.map (fun t : ℝ => φ t x) Filter.atTop)
    exact ⟨z, hz⟩
  have hcl : ∀ x z : M, z ∈ {y : M | MapClusterPt y Filter.atTop (fun t : ℝ => φ t x)} →
      ∀ ε : ℝ, 0 < ε → ∀ s : NNReal,
      ∃ t : NNReal, s ≤ t ∧ dist (g (t : ℝ) (pr x)) (pr z) < ε := by
    intro x z hz ε hε s
    have hz' : MapClusterPt z Filter.atTop (fun t : ℝ => φ t x) := hz
    have hev : ∀ᶠ w in nhds z, dist (pr w) (pr z) < ε := nbhd_pr pr hpr z ε hε
    have hfr := hz'.frequently hev
    obtain ⟨b, hb, hb'⟩ := (Filter.frequently_atTop.1 hfr) (s : ℝ)
    have h0 : (0 : ℝ) ≤ b := le_trans s.2 hb
    refine ⟨⟨b, h0⟩, ?_, ?_⟩
    · exact NNReal.coe_le_coe.1 (show (s : ℝ) ≤ ((⟨b, h0⟩ : NNReal) : ℝ) from hb)
    · show dist (g b (pr x)) (pr z) < ε
      rw [← hsemi b x]
      exact hb'
  have hF : ∀ A ∈ F, ∃ x0 : M, ∀ z ∈ A,
      OrbRel (fun t : NNReal => g (t : ℝ)) pr x0 z := by
    intro A hA
    obtain ⟨_, _, _, ⟨x0, _, hx0⟩, _⟩ := hatt A hA
    refine ⟨x0, ?_⟩
    intro z hz ε hε
    obtain ⟨w, hw, t, ht, htw⟩ :=
      mem_closure_iff_nhds.1 (hx0 hz) _ (nbhd_pr pr hpr z ε hε)
    have htw' : φ t x0 = w := htw
    have h0 : (0 : ℝ) ≤ t := ht
    refine ⟨⟨t, h0⟩, ?_⟩
    show dist (g t (pr x0)) (pr z) < ε
    rw [← hsemi t x0, htw']
    exact hw
  have hd : Dense {x : M | ∃ A ∈ F,
      {y : M | MapClusterPt y Filter.atTop (fun t : ℝ => φ t x)} ⊆ A} := by
    refine Dense.mono ?_ (null_dense n hnull)
    intro w hw
    by_contra hcon
    exact hw (fun A hA hb => hcon ⟨A, hA, fun v hv => hb v hv⟩)
  have haddN : ∀ (s t : NNReal) (p : Y),
      g ((s + t : NNReal) : ℝ) p = g (s : ℝ) (g (t : ℝ) p) := by
    intro s t p
    rw [NNReal.coe_add]
    exact hgadd _ _ _
  have key : OrbRel (fun t : NNReal => g (t : ℝ)) pr x y :=
    core (T := NNReal) (fun m k h => ⟨k - m, (tsub_add_cancel_of_le h).symm⟩)
      (fun t : NNReal => g (t : ℝ)) pr hpr
      (fun t p q => (hg (t : ℝ)).dist_eq p q)
      haddN
      (fun x : M => {y : M | MapClusterPt y Filter.atTop (fun t : ℝ => φ t x)})
      hne hcl 0 F hfin hF hd x y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht⟩ := key ε hε
  exact ⟨g (t : ℝ) (pr x), ⟨(t : ℝ), t.2, rfl⟩, lt_of_eq_of_lt (dist_comm _ _) ht⟩

theorem main : Hypothesis → Result := by
  intro h n M _ _ _ _ _ _ r hr
  obtain ⟨h1, h2, h3⟩ := h n M r hr
  refine ⟨dense_mono' _ ?_ h1, dense_mono' _ ?_ h2, dense_mono' _ ?_ h3⟩
  · intro f hf
    exact map_case n (fun p : M => f p) hf
  · intro f hf
    exact map_case n f.1 hf
  · rintro X ⟨φ, hφ, hfa⟩
    exact ⟨φ, hφ, flow_case n φ hfa⟩
