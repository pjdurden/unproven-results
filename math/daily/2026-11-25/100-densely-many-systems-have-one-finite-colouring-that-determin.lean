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
/-- A continuous function that never increases along orbits of `f`. -/
def IsEnergy {M : Type} [TopologicalSpace M] (f : M → M) (V : M → ℝ) : Prop :=
  Continuous V ∧ ∀ x, V (f x) ≤ V x

/-- One finite colouring of `M` and one Lebesgue-null set, both independent of the energy,
such that off the null set the terminal value of every energy is determined by the colour
of the initial point. -/
def FinitelyManyTerminalEnergies (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Eu n) M] (f : M → M) : Prop :=
  ∃ (N : ℕ) (c : M → Fin N) (E : Set M), LebesgueNull n E ∧
    ∀ V : M → ℝ, IsEnergy f V → ∃ v : Fin N → ℝ, ∀ x : M, x ∉ E →
      Filter.Tendsto (fun m : ℕ => V (f^[m] x)) Filter.atTop (nhds (v (c x)))

/-- Systems with finitely many terminal energies are `C^r` dense among diffeomorphisms and
among self-maps of every closed manifold, for every `r ≥ 1`. -/
def Result : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold (modelWithCornersSelf ℝ (Eu n)) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [CompactSpace M] [T2Space M] (r : ℕ∞), 1 ≤ r →
    (@Dense (DiffR n M r) (crTopology n M r)
      {f : DiffR n M r | FinitelyManyTerminalEnergies n (fun p : M => f p)}) ∧
    (@Dense (MapR n M r) (crMapTopology n M r)
      {f : MapR n M r | FinitelyManyTerminalEnergies n f.1})

-- @@ Proof
theorem energy_antitone {M : Type} {f : M → M} {V : M → ℝ}
    (h : ∀ x, V (f x) ≤ V x) (x : M) : Antitone (fun m : ℕ => V (f^[m] x)) := by
  apply antitone_nat_of_succ_le
  intro m
  show V (f^[m + 1] x) ≤ V (f^[m] x)
  rw [Function.iterate_succ_apply']
  exact h _

theorem iterate_preimage {M : Type} {f : M → M} {A : Set M} (hA : f '' A = A) (T : ℕ) :
    ∀ a ∈ A, ∃ b ∈ A, f^[T] b = a := by
  induction T with
  | zero => exact fun a ha => ⟨a, ha, rfl⟩
  | succ T ih =>
    intro a ha
    obtain ⟨b, hb, hba⟩ := ih a ha
    have hb' : b ∈ f '' A := by
      rw [hA]
      exact hb
    obtain ⟨d, hd, hdb⟩ := hb'
    refine ⟨d, hd, ?_⟩
    rw [Function.iterate_succ_apply, hdb, hba]

theorem energy_const {M : Type} [TopologicalSpace M] {f : M → M} {V : M → ℝ}
    (hf : Continuous f) (hV : Continuous V) (h : ∀ x, V (f x) ≤ V x) {A : Set M}
    (hA : f '' A = A) {x : M} (hx : x ∈ A)
    (hd : A ⊆ closure (Set.range (fun m : ℕ => f^[m] x))) :
    ∀ a ∈ A, V a = V x := by
  have hle : ∀ T : ℕ, ∀ a ∈ A, V (f^[T] a) ≤ V (f^[T] x) := by
    intro T a ha
    have hcl : IsClosed {z : M | V (f^[T] z) ≤ V (f^[T] x)} :=
      isClosed_le (hV.comp (hf.iterate T)) continuous_const
    have hsub : Set.range (fun m : ℕ => f^[m] x) ⊆ {z : M | V (f^[T] z) ≤ V (f^[T] x)} := by
      rintro _ ⟨m, rfl⟩
      show V (f^[T] (f^[m] x)) ≤ V (f^[T] x)
      rw [← Function.iterate_add_apply f T m x]
      exact energy_antitone h x (Nat.le_add_right T m)
    exact closure_minimal hsub hcl (hd ha)
  have hge : ∀ T : ℕ, V x ≤ V (f^[T] x) := by
    intro T
    obtain ⟨b, hb, hbx⟩ := iterate_preimage hA T x hx
    have h1 := hle T b hb
    rw [hbx] at h1
    exact h1
  intro a ha
  apply le_antisymm
  · exact hle 0 a ha
  · have hcl : IsClosed {z : M | V x ≤ V z} := isClosed_le continuous_const hV
    have hsub : Set.range (fun m : ℕ => f^[m] x) ⊆ {z : M | V x ≤ V z} := by
      rintro _ ⟨m, rfl⟩
      exact hge m
    exact closure_minimal hsub hcl (hd ha)

theorem energy_tendsto {M : Type} [TopologicalSpace M] [CompactSpace M] {f : M → M}
    {V : M → ℝ} (hV : Continuous V) (h : ∀ x, V (f x) ≤ V x) {A : Set M} {x : M}
    (hb : x ∈ basin f A) {r : ℝ} (hr : ∀ a ∈ A, V a = r) :
    Filter.Tendsto (fun m : ℕ => V (f^[m] x)) Filter.atTop (nhds r) := by
  have hbdd : BddBelow (Set.range (fun m : ℕ => V (f^[m] x))) := by
    refine (isCompact_range hV).bddBelow.mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨f^[m] x, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
      Filter.Tendsto (fun m : ℕ => V (f^[m] x)) Filter.atTop (nhds L) :=
    ⟨_, tendsto_atTop_ciInf (energy_antitone h x) hbdd⟩
  have hex : ∃ y : M, ClusterPt y (Filter.map (fun m : ℕ => f^[m] x) Filter.atTop) := by
    obtain ⟨y, -, hy⟩ := (isCompact_univ : IsCompact (Set.univ : Set M))
      (show Filter.map (fun m : ℕ => f^[m] x) Filter.atTop ≤ Filter.principal Set.univ by simp)
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hex
  have hyo : y ∈ omegaSet f x := hy
  have hsub : omegaSet f x ⊆ A := hb
  have hyr : V y = r := hr y (hsub hyo)
  have hL' : Filter.Tendsto (V ∘ (fun m : ℕ => f^[m] x)) Filter.atTop (nhds L) := hL
  have hT : Filter.Tendsto V (Filter.map (fun m : ℕ => f^[m] x) Filter.atTop) (nhds L) :=
    Filter.tendsto_map' hL'
  have hc : ClusterPt (V y) (nhds L) := ClusterPt.map hy hV.continuousAt hT
  have hyL : V y = L := eq_of_nhds_neBot hc
  have hLr : L = r := hyL.symm.trans hyr
  rw [← hLr]
  exact hL

theorem finite_energy (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [CompactSpace M] (f : M → M) (hf : Continuous f) (H : FiniteAttractors n f) :
    FinitelyManyTerminalEnergies n f := by
  classical
  obtain ⟨F, hFin, hAtt, hnull⟩ := H
  haveI : Finite ↥F := hFin.to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option ↥F)
  have hcol : ∀ x : M, ∃ o : Option ↥F, (¬ ∀ A ∈ F, x ∉ basin f A) →
      ∃ A : ↥F, o = some A ∧ x ∈ basin f A.1 := by
    intro x
    by_cases hx : ∃ A : ↥F, x ∈ basin f A.1
    · obtain ⟨A, hA⟩ := hx
      exact ⟨some A, fun _ => ⟨A, rfl, hA⟩⟩
    · refine ⟨none, fun h => ?_⟩
      exact absurd (fun A hA hb => hx ⟨⟨A, hA⟩, hb⟩) h
  choose c0 hc0 using hcol
  refine ⟨N, fun x => e (c0 x), {x : M | ∀ A ∈ F, x ∉ basin f A}, hnull, ?_⟩
  intro V hV
  have hval : ∀ o : Option ↥F, ∃ r : ℝ, ∀ A : ↥F, o = some A → ∀ a ∈ A.1, V a = r := by
    intro o
    cases o with
    | none => exact ⟨0, fun A h => by cases h⟩
    | some B =>
      obtain ⟨-, -, hinv, ⟨x, hx, hd⟩, -⟩ := hAtt B.1 B.2
      refine ⟨V x, ?_⟩
      intro A h a ha
      have hBA : A = B := (Option.some.inj h).symm
      rw [hBA] at ha
      exact energy_const hf hV.1 hV.2 hinv hx hd a ha
  choose v hv using hval
  refine ⟨fun i => v (e.symm i), ?_⟩
  intro x hx
  obtain ⟨A, hoA, hb⟩ := hc0 x hx
  show Filter.Tendsto (fun m : ℕ => V (f^[m] x)) Filter.atTop
    (nhds (v (e.symm (e (c0 x)))))
  rw [e.symm_apply_apply]
  exact energy_tendsto hV.1 hV.2 hb (hv (c0 x) A hoA)

theorem main : Hypothesis → Result := by
  intro H n M _ _ _ _ _ r hr
  obtain ⟨h1, h2, -⟩ := H n M r hr
  constructor
  · letI : TopologicalSpace (DiffR n M r) := crTopology n M r
    refine Dense.mono ?_ h1
    intro f hf
    have hf' : FiniteAttractors n (fun p : M => f p) := hf
    have hcont : Continuous (fun p : M => f p) := by
      first
        | exact f.continuous
        | exact f.contMDiff.continuous
    exact finite_energy n (fun p : M => f p) hcont hf'
  · letI : TopologicalSpace (MapR n M r) := crMapTopology n M r
    refine Dense.mono ?_ h2
    intro f hf
    have hf' : FiniteAttractors n f.1 := hf
    have hcont : Continuous f.1 := f.2.continuous
    exact finite_energy n f.1 hcont hf'
