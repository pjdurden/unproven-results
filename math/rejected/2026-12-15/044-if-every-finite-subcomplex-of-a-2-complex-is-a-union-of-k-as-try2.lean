-- @@ Hyp
open Topology Topology.RelCWComplex

/-- A space is aspherical if every homotopy group `π_n` with `n ≥ 2` is trivial at every basepoint. -/
def IsAsphericalSpace (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ y : Y, Subsingleton (HomotopyGroup (Fin n) Y y)

/-- Whitehead's asphericity conjecture (1941): every connected subcomplex of a
connected aspherical CW complex of dimension at most 2 is aspherical. -/
def Hypothesis : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    -- `C` has dimension at most 2: no cells of dimension greater than 2
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Stmt
open Topology Topology.RelCWComplex

/-- The subcomplex `F` consists of finitely many cells. -/
def HasFinitelyManyCells {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (F : Subcomplex C) : Prop :=
  Set.Finite {p : (Σ n : ℕ, RelCWComplex.cell C n) | p.2 ∈ F.I p.1}

/-- The subcomplex `F` is a union of `k` aspherical subcomplexes (overlaps allowed). -/
def IsUnionOfAspherical {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (k : ℕ) (F : Subcomplex C) : Prop :=
  ∃ G : Fin k → Subcomplex C,
    (∀ i, IsAsphericalSpace (G i).carrier) ∧ (⋃ i, (G i).carrier) = F.carrier

/-- If every finite subcomplex of a CW complex `C` of dimension at most 2 is a union of `k`
aspherical subcomplexes, then `C` is a union of `k` aspherical subcomplexes,
no two of which share a 2-cell. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    ∀ k : ℕ,
      (∀ F : Subcomplex C, HasFinitelyManyCells F → IsUnionOfAspherical k F) →
      ∃ G : Fin k → Subcomplex C,
        (∀ i, IsAsphericalSpace (G i).carrier) ∧
        (⋃ i, (G i).carrier) = C ∧
        ∀ i j, i ≠ j → Disjoint ((G i).I 2) ((G j).I 2)

-- @@ Proof
open Topology Topology.RelCWComplex

/-! ### Asphericity in terms of maps of cubes -/

theorem homotopic_of_subsingleton {Y : Type} [TopologicalSpace Y] {n : ℕ} {y : Y}
    (h : Subsingleton (HomotopyGroup (Fin n) Y y)) (f g : GenLoop (Fin n) Y y) :
    GenLoop.Homotopic f g := by
  have e : Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y) f =
      Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y) g := @Subsingleton.elim _ h _ _
  exact Quotient.exact e

theorem subsingleton_of_homotopic {Y : Type} [TopologicalSpace Y] {n : ℕ} {y : Y}
    (h : ∀ f g : GenLoop (Fin n) Y y, GenLoop.Homotopic f g) :
    Subsingleton (HomotopyGroup (Fin n) Y y) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, hf⟩ := Quotient.exists_rep (s := GenLoop.Homotopic.setoid (Fin n) y) a
  obtain ⟨g, hg⟩ := Quotient.exists_rep (s := GenLoop.Homotopic.setoid (Fin n) y) b
  have e : Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y) f =
      Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y) g := Quotient.sound (h f g)
  exact hf.symm.trans (e.trans hg)

/-- Any two `n`-loops in `A` (with `n ≥ 2`) are homotopic inside `A`. -/
def Kills {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ x : X, x ∈ A → ∀ f g : C(Fin n → unitInterval, X),
    (∀ y, f y ∈ A) → (∀ y, g y ∈ A) →
    (∀ y ∈ Cube.boundary (Fin n), f y = x) → (∀ y ∈ Cube.boundary (Fin n), g y = x) →
    ∃ H : C(unitInterval × (Fin n → unitInterval), X),
      (∀ p, H p ∈ A) ∧ (∀ y, H (0, y) = f y) ∧ (∀ y, H (1, y) = g y) ∧
      ∀ t, ∀ y ∈ Cube.boundary (Fin n), H (t, y) = x

theorem kills_of_aspherical {X : Type} [TopologicalSpace X] {A : Set X}
    (h : IsAsphericalSpace A) : Kills A := by
  intro n hn x hx f g hf hg hfb hgb
  have cf : Continuous (fun y => (⟨f y, hf y⟩ : A)) := f.continuous.subtype_mk hf
  have cg : Continuous (fun y => (⟨g y, hg y⟩ : A)) := g.continuous.subtype_mk hg
  let F : C(Fin n → unitInterval, A) := ⟨fun y => ⟨f y, hf y⟩, cf⟩
  let G : C(Fin n → unitInterval, A) := ⟨fun y => ⟨g y, hg y⟩, cg⟩
  have hF : ∀ y ∈ Cube.boundary (Fin n), F y = ⟨x, hx⟩ := fun y hy => Subtype.ext (hfb y hy)
  have hG : ∀ y ∈ Cube.boundary (Fin n), G y = ⟨x, hx⟩ := fun y hy => Subtype.ext (hgb y hy)
  have hh : GenLoop.Homotopic (⟨F, hF⟩ : GenLoop (Fin n) A ⟨x, hx⟩) ⟨G, hG⟩ :=
    homotopic_of_subsingleton (h n hn ⟨x, hx⟩) _ _
  have hh' : ContinuousMap.HomotopicRel F G (Cube.boundary (Fin n)) := hh
  obtain ⟨H⟩ := hh'
  have e0 := fun y => congrArg (fun z : A => (z : X)) (H.toHomotopy.map_zero_left y)
  have e1 := fun y => congrArg (fun z : A => (z : X)) (H.toHomotopy.map_one_left y)
  refine ⟨⟨fun p => ((H.toHomotopy.toContinuousMap p : A) : X),
    continuous_subtype_val.comp H.toHomotopy.toContinuousMap.continuous⟩,
    fun p => (H.toHomotopy.toContinuousMap p).2, fun y => e0 y, fun y => e1 y, ?_⟩
  intro t y hy
  have eb : (H.toHomotopy.toContinuousMap (t, y) : A) = F y := by
    first
    | exact H.eq_fst t hy
    | exact H.prop' t y hy
  have eb' := congrArg (fun z : A => (z : X)) eb
  exact eb'.trans (hfb y hy)

theorem aspherical_of_kills {X : Type} [TopologicalSpace X] {A : Set X}
    (h : Kills A) : IsAsphericalSpace A := by
  intro n hn a
  refine subsingleton_of_homotopic fun f g => ?_
  have fb : ∀ y ∈ Cube.boundary (Fin n), f.1 y = a := f.2
  have gb : ∀ y ∈ Cube.boundary (Fin n), g.1 y = a := g.2
  have fb' : ∀ y ∈ Cube.boundary (Fin n), ((f.1 y : A) : X) = (a : X) :=
    fun y hy => by rw [fb y hy]
  have gb' : ∀ y ∈ Cube.boundary (Fin n), ((g.1 y : A) : X) = (a : X) :=
    fun y hy => by rw [gb y hy]
  obtain ⟨H, hA, h0, h1, hb⟩ := h n hn a.1 a.2
    ⟨fun y => ((f.1 y : A) : X), continuous_subtype_val.comp f.1.continuous⟩
    ⟨fun y => ((g.1 y : A) : X), continuous_subtype_val.comp g.1.continuous⟩
    (fun y => (f.1 y).2) (fun y => (g.1 y).2) fb' gb'
  have cH : Continuous (fun p => (⟨H p, hA p⟩ : A)) := H.continuous.subtype_mk hA
  have hh : ContinuousMap.HomotopicRel f.1 g.1 (Cube.boundary (Fin n)) :=
    ⟨{ toFun := fun p => ⟨H p, hA p⟩
       continuous_toFun := cH
       map_zero_left := fun y => Subtype.ext (h0 y)
       map_one_left := fun y => Subtype.ext (h1 y)
       prop' := fun t y hy => Subtype.ext ((hb t y hy).trans (fb' y hy).symm) }⟩
  exact hh

theorem preconnected_I : PreconnectedSpace unitInterval :=
  Subtype.preconnectedSpace isPreconnected_Icc

theorem zero_mem_boundary {n : ℕ} (hn : 2 ≤ n) :
    (fun _ => 0 : Fin n → unitInterval) ∈ Cube.boundary (Fin n) :=
  ⟨⟨0, by omega⟩, Or.inl rfl⟩

theorem kills_component {X : Type} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A)
    (hB : ∀ T : Set X, IsPreconnected T → T ⊆ A → (T ∩ B).Nonempty → T ⊆ B)
    (h : Kills A) : Kills B := by
  intro n hn x hx f g hf hg hfb hgb
  obtain ⟨H, hA, h0, h1, hb⟩ := h n hn x (hBA hx) f g (fun y => hBA (hf y))
    (fun y => hBA (hg y)) hfb hgb
  haveI := preconnected_I
  have hr : IsPreconnected (Set.range H) := isPreconnected_range H.continuous
  have hrA : Set.range H ⊆ A := by
    rintro _ ⟨p, rfl⟩
    exact hA p
  have hz : H (0, fun _ => 0) ∈ B := by
    rw [h0]
    exact hf _
  have hsub : Set.range H ⊆ B := hB _ hr hrA ⟨H (0, fun _ => 0), ⟨_, rfl⟩, hz⟩
  exact ⟨H, fun p => hsub ⟨p, rfl⟩, h0, h1, hb⟩

theorem comp_absorb {X : Type} [TopologicalSpace X] {A : Set X} {x : X} :
    ∀ T : Set X, IsPreconnected T → T ⊆ A → (T ∩ connectedComponentIn A x).Nonempty →
      T ⊆ connectedComponentIn A x := by
  rintro T hT hTA ⟨z, hzT, hz⟩
  rw [connectedComponentIn_eq hz]
  exact hT.subset_connectedComponentIn hzT hTA

/-! ### Cells and saturated sets -/

/-- All cells of `C`. -/
abbrev Cells {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] : Type :=
  Σ n : ℕ, RelCWComplex.cell C n

/-- The union of the open cells in `T`. -/
def Un {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] (T : Set (Cells C)) : Set X :=
  {x | ∃ q ∈ T, x ∈ openCell (C := C) q.1 q.2}

/-- Closed cells of members of `T` are covered by open cells of members of `T`. -/
def Full {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] (T : Set (Cells C)) : Prop :=
  ∀ p ∈ T, ∀ x ∈ closedCell (C := C) p.1 p.2, ∃ q ∈ T, x ∈ openCell (C := C) q.1 q.2

/-- Closed subsets of `C` containing every open cell they meet. -/
def Sat {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] (A : Set X) : Prop :=
  IsClosed A ∧ A ⊆ C ∧ ∀ (n : ℕ) (j : RelCWComplex.cell C n),
    (openCell (C := C) n j ∩ A).Nonempty → openCell (C := C) n j ⊆ A

/-- The cells meeting `K`. -/
def Meets {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] (K : Set X) :
    Set (Cells C) :=
  {p | (openCell (C := C) p.1 p.2 ∩ K).Nonempty}

variable {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

theorem closed_cases {n : ℕ} {j : RelCWComplex.cell C n} {x : X}
    (hx : x ∈ closedCell (C := C) n j) :
    x ∈ openCell (C := C) n j ∨ x ∈ cellFrontier (C := C) n j := by
  obtain ⟨y, hy, rfl⟩ := hx
  rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hy) with h | h
  · exact Or.inl ⟨y, Metric.mem_ball.2 h, rfl⟩
  · exact Or.inr ⟨y, Metric.mem_sphere.2 h, rfl⟩

theorem open_sub_closed (n : ℕ) (j : RelCWComplex.cell C n) :
    openCell (C := C) n j ⊆ closedCell (C := C) n j := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, Metric.ball_subset_closedBall hy, rfl⟩

theorem openCell_ne (n : ℕ) (j : RelCWComplex.cell C n) :
    (openCell (C := C) n j).Nonempty :=
  ⟨RelCWComplex.map (C := C) n j 0, 0, Metric.mem_ball_self one_pos, rfl⟩

theorem openCell_preconn (n : ℕ) (j : RelCWComplex.cell C n) :
    IsPreconnected (openCell (C := C) n j) := by
  have h := ((convex_ball (0 : Fin n → ℝ) 1).isPreconnected).image
    (RelCWComplex.map (C := C) n j)
    ((RelCWComplex.continuousOn (C := C) n j).mono Metric.ball_subset_closedBall)
  exact h

theorem isClosed_cc (n : ℕ) (j : RelCWComplex.cell C n) :
    IsClosed (closedCell (C := C) n j) := by
  have h := ((isCompact_closedBall (0 : Fin n → ℝ) 1).image_of_continuousOn
    (RelCWComplex.continuousOn (C := C) n j)).isClosed
  exact h

theorem cc_sub_closure (n : ℕ) (j : RelCWComplex.cell C n) :
    closedCell (C := C) n j ⊆ closure (openCell (C := C) n j) := by
  have hc : ContinuousOn (RelCWComplex.map (C := C) n j)
      (closure (Metric.ball (0 : Fin n → ℝ) 1)) := by
    rw [closure_ball (0 : Fin n → ℝ) one_ne_zero]
    exact RelCWComplex.continuousOn (C := C) n j
  have h := hc.image_closure
  rw [closure_ball (0 : Fin n → ℝ) one_ne_zero] at h
  exact h

theorem cell_unique {n m : ℕ} {i : RelCWComplex.cell C n} {j : RelCWComplex.cell C m} {x : X}
    (hi : x ∈ openCell (C := C) n i) (hj : x ∈ openCell (C := C) m j) :
    (⟨n, i⟩ : Cells C) = ⟨m, j⟩ := by
  by_contra h
  first
  | exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (C := C) h) hi hj
  | exact Set.disjoint_left.1 (RelCWComplex.pairwiseDisjoint' (C := C)
      (Set.mem_univ _) (Set.mem_univ _) h) hi hj

/-- A closed cell is covered by finitely many open cells: itself and cells of lower dimension. -/
theorem closedCell_finite (n : ℕ) (j : RelCWComplex.cell C n) :
    ∃ Q : Set (Cells C), Q.Finite ∧ ∀ x ∈ closedCell (C := C) n j,
      ∃ q ∈ Q, x ∈ openCell (C := C) q.1 q.2 ∧ (q = ⟨n, j⟩ ∨ q.1 < n) := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := C) n j
  refine ⟨insert (⟨n, j⟩ : Cells C) (⋃ m ∈ Set.Iio n,
    (fun i => (⟨m, i⟩ : Cells C)) '' (I m : Set (RelCWComplex.cell C m))), ?_, ?_⟩
  · exact ((Set.finite_Iio n).biUnion fun m _ => (I m).finite_toSet.image _).insert _
  · intro x hx
    rcases closed_cases hx with h | h
    · exact ⟨⟨n, j⟩, Set.mem_insert _ _, h, Or.inl rfl⟩
    · have h' := hI h
      simp only [Set.mem_iUnion] at h'
      obtain ⟨m, hm, i, hi, hxi⟩ := h'
      exact ⟨⟨m, i⟩, Or.inr (Set.mem_iUnion₂.2 ⟨m, hm, ⟨i, Finset.mem_coe.2 hi, rfl⟩⟩),
        hxi, Or.inr hm⟩

theorem exists_cell {x : X} (hx : x ∈ C) :
    ∃ (n : ℕ) (j : RelCWComplex.cell C n), x ∈ openCell (C := C) n j := by
  first
  | (have h := (Set.ext_iff.1 (CWComplex.iUnion_openCell_eq_complex (C := C)) x).2 hx
     simp only [Set.mem_iUnion] at h
     exact h)
  | (have h := (Set.ext_iff.1 (RelCWComplex.union' (C := C)) x).2 hx
     rcases h with h | h
     · exact False.elim h
     · simp only [Set.mem_iUnion] at h
       obtain ⟨n, j, h⟩ := h
       obtain ⟨Q, _, hQ⟩ := closedCell_finite (C := C) n j
       obtain ⟨q, _, hq, _⟩ := hQ x h
       exact ⟨q.1, q.2, hq⟩)

theorem openCell_sub (n : ℕ) (j : RelCWComplex.cell C n) : openCell (C := C) n j ⊆ C := by
  intro x hx
  first
  | exact RelCWComplex.openCell_subset_complex (C := C) n j hx
  | exact RelCWComplex.closedCell_subset_complex (C := C) n j (open_sub_closed n j hx)
  | exact (Set.ext_iff.1 (RelCWComplex.union' (C := C)) x).1
      (Or.inr (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨j, open_sub_closed n j hx⟩⟩))

theorem closed_crit {A : Set X} (hA : A ⊆ C)
    (key : ∀ (n : ℕ) (j : RelCWComplex.cell C n),
      Disjoint A (openCell (C := C) n j) ∨ IsClosed (A ∩ closedCell (C := C) n j)) :
    IsClosed A := by
  first
  | exact CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C) hA
      (fun n _ j => key n j)
  | exact CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C) hA key
  | exact RelCWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C) hA
      (by simp) (fun n _ j => key n j)

theorem mem_carrier_iff (E : Subcomplex C) (x : X) :
    x ∈ E.carrier ↔ ∃ (n : ℕ) (j : RelCWComplex.cell C n),
      j ∈ E.I n ∧ x ∈ openCell (C := C) n j := by
  have e := Set.ext_iff.1 E.union' x
  constructor
  · intro hx
    rcases e.2 hx with h | h
    · exact False.elim h
    · obtain ⟨n, h⟩ := Set.mem_iUnion.1 h
      obtain ⟨j, h⟩ := Set.mem_iUnion.1 h
      first
      | exact ⟨n, j.1, j.2, h⟩
      | (obtain ⟨hj, h⟩ := Set.mem_iUnion.1 h
         exact ⟨n, j, hj, h⟩)
  · rintro ⟨n, j, hj, hx⟩
    refine e.1 (Or.inr (Set.mem_iUnion.2 ⟨n, ?_⟩))
    first
    | exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩
    | exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, hx⟩⟩

theorem sat_sub (E : Subcomplex C) : Sat C E.carrier := by
  refine ⟨E.closed', ?_, ?_⟩
  · intro x hx
    obtain ⟨n, j, _, h⟩ := (mem_carrier_iff E x).1 hx
    exact openCell_sub n j h
  · rintro n j ⟨x, hx, hxE⟩
    obtain ⟨m, i, hi, hxi⟩ := (mem_carrier_iff E x).1 hxE
    have e : (⟨n, j⟩ : Cells C) = ⟨m, i⟩ := cell_unique hx hxi
    cases e
    intro y hy
    exact (mem_carrier_iff E y).2 ⟨_, _, hi, hy⟩

/-- A saturated set is the carrier of a subcomplex. -/
def Sat.toSub {A : Set X} (h : Sat C A) : Subcomplex C where
  carrier := A
  I := fun n => {j | openCell (C := C) n j ⊆ A}
  closed' := h.1
  union' := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact False.elim hx
      · obtain ⟨n, hx⟩ := Set.mem_iUnion.1 hx
        obtain ⟨j, hx⟩ := Set.mem_iUnion.1 hx
        first
        | (have hj : openCell (C := C) n j.1 ⊆ A := j.2
           exact hj hx)
        | (obtain ⟨hj, hx⟩ := Set.mem_iUnion.1 hx
           have hj' : openCell (C := C) n j ⊆ A := hj
           exact hj' hx)
    · intro hx
      obtain ⟨n, j, hj⟩ := exists_cell (h.2.1 hx)
      have hs : openCell (C := C) n j ⊆ A := h.2.2 n j ⟨x, hj, hx⟩
      refine Or.inr (Set.mem_iUnion.2 ⟨n, ?_⟩)
      first
      | exact Set.mem_iUnion.2 ⟨⟨j, hs⟩, hj⟩
      | exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hs, hj⟩⟩

theorem sat_closedCell {A : Set X} (h : Sat C A) {n : ℕ} {j : RelCWComplex.cell C n}
    (hj : openCell (C := C) n j ⊆ A) : closedCell (C := C) n j ⊆ A :=
  (cc_sub_closure n j).trans (closure_minimal hj h.1)

theorem sat_inter {A B : Set X} (h : Sat C A) (h' : Sat C B) : Sat C (A ∩ B) := by
  refine ⟨h.1.inter h'.1, Set.inter_subset_left.trans h.2.1, ?_⟩
  rintro n j ⟨z, hz, h1, h2⟩
  exact Set.subset_inter (h.2.2 n j ⟨z, hz, h1⟩) (h'.2.2 n j ⟨z, hz, h2⟩)

theorem sat_component {A : Set X} (h : Sat C A) (x : X) :
    Sat C (connectedComponentIn A x) := by
  refine ⟨?_, (connectedComponentIn_subset A x).trans h.2.1, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    rcases Set.eq_empty_or_nonempty (connectedComponentIn A x) with h0 | ⟨z, hz⟩
    · simp [h0]
    · exact comp_absorb _ isPreconnected_connectedComponentIn.closure
        (closure_minimal (connectedComponentIn_subset A x) h.1) ⟨z, subset_closure hz, hz⟩
  · rintro n j ⟨z, hz, hzA⟩
    exact comp_absorb _ (openCell_preconn n j)
      (h.2.2 n j ⟨z, hz, connectedComponentIn_subset A x hzA⟩) ⟨z, hz, hzA⟩

theorem mem_of_sub {T : Set (Cells C)} {n : ℕ} {j : RelCWComplex.cell C n}
    (h : openCell (C := C) n j ⊆ Un C T) : (⟨n, j⟩ : Cells C) ∈ T := by
  obtain ⟨z, hz⟩ := openCell_ne (C := C) n j
  obtain ⟨⟨m, i⟩, hq, hzq⟩ := h hz
  have e : (⟨n, j⟩ : Cells C) = ⟨m, i⟩ := cell_unique hz hzq
  rw [e]
  exact hq

theorem sat_of_full {T : Set (Cells C)} (hT : Full C T) : Sat C (Un C T) := by
  have hsub : Un C T ⊆ C := by
    rintro x ⟨q, _, hx⟩
    exact openCell_sub q.1 q.2 hx
  refine ⟨closed_crit hsub ?_, hsub, ?_⟩
  · intro n j
    by_cases h : (⟨n, j⟩ : Cells C) ∈ T
    · right
      have e : Un C T ∩ closedCell (C := C) n j = closedCell (C := C) n j :=
        Set.inter_eq_right.2 (fun x hx => hT ⟨n, j⟩ h x hx)
      rw [e]
      exact isClosed_cc n j
    · left
      rw [Set.disjoint_left]
      rintro x ⟨⟨m, i⟩, hq, hxq⟩ hx
      have e : (⟨m, i⟩ : Cells C) = ⟨n, j⟩ := cell_unique hxq hx
      rw [e] at hq
      exact h hq
  · rintro n j ⟨x, hx, ⟨⟨m, i⟩, hq, hxq⟩⟩
    have e : (⟨m, i⟩ : Cells C) = ⟨n, j⟩ := cell_unique hxq hx
    rw [e] at hq
    intro y hy
    exact ⟨⟨n, j⟩, hq, hy⟩

/-! ### Finite hulls and compact sets -/

theorem hull (n : ℕ) : ∀ j : RelCWComplex.cell C n,
    ∃ T : Set (Cells C), T.Finite ∧ (⟨n, j⟩ : Cells C) ∈ T ∧ Full C T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j
    obtain ⟨Q, hQf, hQ⟩ := closedCell_finite (C := C) n j
    have ih' : ∀ q : Cells C, ∃ T : Set (Cells C), T.Finite ∧ (q.1 < n → q ∈ T) ∧ Full C T := by
      intro q
      by_cases hq : q.1 < n
      · obtain ⟨T, h1, h2, h3⟩ := ih q.1 hq q.2
        exact ⟨T, h1, fun _ => h2, h3⟩
      · exact ⟨∅, Set.finite_empty, fun h => absurd h hq, fun p hp => False.elim hp⟩
    choose P hP1 hP2 hP3 using ih'
    refine ⟨insert (⟨n, j⟩ : Cells C) (⋃ q ∈ Q, P q), ?_, Set.mem_insert _ _, ?_⟩
    · exact (hQf.biUnion fun q _ => hP1 q).insert _
    · intro p hp x hx
      rcases hp with hp | hp
      · subst hp
        obtain ⟨q, hqQ, hxq, hq⟩ := hQ x hx
        rcases hq with hq | hq
        · exact ⟨q, Or.inl hq, hxq⟩
        · exact ⟨q, Or.inr (Set.mem_iUnion₂.2 ⟨q, hqQ, hP2 q hq⟩), hxq⟩
      · obtain ⟨q, hqQ, hp⟩ := Set.mem_iUnion₂.1 hp
        obtain ⟨r, hr, hxr⟩ := hP3 q p hp x hx
        exact ⟨r, Or.inr (Set.mem_iUnion₂.2 ⟨q, hqQ, hr⟩), hxr⟩

theorem hull_set (s : Set (Cells C)) (hs : s.Finite) :
    ∃ T : Set (Cells C), T.Finite ∧ s ⊆ T ∧ Full C T := by
  have h : ∀ p : Cells C, ∃ T : Set (Cells C), T.Finite ∧ p ∈ T ∧ Full C T :=
    fun p => hull p.1 p.2
  choose P h1 h2 h3 using h
  refine ⟨⋃ p ∈ s, P p, hs.biUnion fun p _ => h1 p,
    fun p hp => Set.mem_iUnion₂.2 ⟨p, hp, h2 p⟩, ?_⟩
  intro p hp x hx
  obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.1 hp
  obtain ⟨r, hr, hxr⟩ := h3 q p hp x hx
  exact ⟨r, Set.mem_iUnion₂.2 ⟨q, hq, hr⟩, hxr⟩

theorem finite_toSub {T : Set (Cells C)} (hT : T.Finite) (h : Sat C (Un C T)) :
    HasFinitelyManyCells h.toSub := by
  refine Set.Finite.subset hT ?_
  rintro ⟨n, j⟩ hp
  have hp' : openCell (C := C) n j ⊆ Un C T := hp
  exact mem_of_sub hp'

theorem compact_finite_cells {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    (Meets C K).Finite := by
  classical
  have hpt : ∀ p : Meets C K, ∃ x, x ∈ openCell (C := C) p.1.1 p.1.2 ∧ x ∈ K := by
    intro p
    obtain ⟨x, h1, h2⟩ := p.2
    exact ⟨x, h1, h2⟩
  choose t ht htK using hpt
  have inj : Function.Injective t := by
    intro p q e
    apply Subtype.ext
    have h2 := ht q
    rw [← e] at h2
    exact cell_unique (ht p) h2
  have hcl : ∀ A : Set X, A ⊆ Set.range t → IsClosed A := by
    intro A hA
    have hAC : A ⊆ C := by
      intro x hx
      obtain ⟨p, rfl⟩ := hA hx
      exact hKC (htK p)
    refine closed_crit hAC ?_
    intro n j
    right
    obtain ⟨Q, hQf, hQ⟩ := closedCell_finite (C := C) n j
    have hfin : (t '' ((fun p : Meets C K => (p : Cells C)) ⁻¹' Q)).Finite :=
      (hQf.preimage (Subtype.val_injective.injOn)).image t
    refine (hfin.subset ?_).isClosed
    rintro x ⟨hxA, hxc⟩
    obtain ⟨p, rfl⟩ := hA hxA
    obtain ⟨q, hqQ, hxq, _⟩ := hQ _ hxc
    have e : (p : Cells C) = q := cell_unique (ht p) hxq
    refine ⟨p, ?_, rfl⟩
    show (p : Cells C) ∈ Q
    rw [e]
    exact hqQ
  obtain ⟨u, hu⟩ := hK.elim_finite_subcover (fun x : X => (Set.range t \ {x})ᶜ)
    (fun x => (hcl _ Set.diff_subset).isOpen_compl)
    (fun x _ => Set.mem_iUnion.2 ⟨x, fun h => h.2 rfl⟩)
  have hr : Set.range t ⊆ (u : Set X) := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨x, hx, hp⟩ := Set.mem_iUnion₂.1 (hu (htK p))
    by_contra hne
    refine hp ⟨⟨p, rfl⟩, fun h => hne ?_⟩
    have h' : t p = x := h
    rw [h']
    exact Finset.mem_coe.2 hx
  have hfin : (Set.range t).Finite := u.finite_toSet.subset hr
  haveI : Finite (Set.range t) := hfin.to_subtype
  haveI : Finite (Meets C K) :=
    Finite.of_injective (fun p => (⟨t p, p, rfl⟩ : Set.range t))
      (fun p q e => inj (Subtype.ext_iff.1 e))
  exact Set.toFinite _

/-! ### The use of the hypothesis -/

theorem connected_step (hyp : Hypothesis)
    (hdim : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n))
    {W G : Set X} (hW : Sat C W) (hG : Sat C G) (hWG : W ⊆ G)
    (cW : IsConnected W) (cG : IsConnected G) (h : Kills G) : Kills W := by
  letI inst : CWComplex G := CWComplex.Subcomplex.instCWComplex hG.toSub
  have key : ∀ (n : ℕ) (j : RelCWComplex.cell G n), ∃ i : RelCWComplex.cell C n,
      openCell (C := G) n j = openCell (C := C) n i := by
    intro n j
    exact ⟨(show hG.toSub.I n from j).1, rfl⟩
  have sW : Sat G W := by
    refine ⟨hW.1, hWG, ?_⟩
    intro n j hj
    obtain ⟨i, hi⟩ := key n j
    rw [hi] at hj ⊢
    exact hW.2.2 n i hj
  have hd : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell G n) := by
    intro n hn
    refine ⟨fun j => ?_⟩
    obtain ⟨i, _⟩ := key n j
    exact (hdim n hn).false i
  have hasp : IsAsphericalSpace sW.toSub.carrier :=
    hyp X G hd cG (aspherical_of_kills h) sW.toSub cW
  exact kills_of_aspherical (A := W) hasp

theorem heredity (hyp : Hypothesis)
    (hdim : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n))
    {W G : Set X} (hW : Sat C W) (hG : Sat C G) (hWG : W ⊆ G) (h : Kills G) : Kills W := by
  intro n hn x hx f g hf hg hfb hgb
  have hxW : x ∈ connectedComponentIn W x := mem_connectedComponentIn hx
  have hxG : x ∈ connectedComponentIn G x := mem_connectedComponentIn (hWG hx)
  have sub : connectedComponentIn W x ⊆ connectedComponentIn G x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hxW
      ((connectedComponentIn_subset W x).trans hWG)
  have kG : Kills (connectedComponentIn G x) :=
    kills_component (connectedComponentIn_subset G x) comp_absorb h
  have kW : Kills (connectedComponentIn W x) :=
    connected_step hyp hdim (sat_component hW x) (sat_component hG x) sub
      ⟨⟨x, hxW⟩, isPreconnected_connectedComponentIn⟩
      ⟨⟨x, hxG⟩, isPreconnected_connectedComponentIn⟩ kG
  haveI := preconnected_I
  have aux : ∀ u : C(Fin n → unitInterval, X), (∀ y, u y ∈ W) →
      (∀ y ∈ Cube.boundary (Fin n), u y = x) → ∀ y, u y ∈ connectedComponentIn W x := by
    intro u hu hub y
    have hr : IsPreconnected (Set.range u) := isPreconnected_range u.continuous
    have hxr : x ∈ Set.range u := ⟨fun _ => 0, hub _ (zero_mem_boundary hn)⟩
    have hrW : Set.range u ⊆ W := by
      rintro _ ⟨z, rfl⟩
      exact hu z
    exact hr.subset_connectedComponentIn hxr hrW ⟨y, rfl⟩
  obtain ⟨H, hH, h0, h1, hb⟩ := kW n hn x hxW f g (aux f hf hfb) (aux g hg hgb) hfb hgb
  exact ⟨H, fun p => connectedComponentIn_subset W x (hH p), h0, h1, hb⟩

/-! ### The main theorem -/

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro X i1 i2 C i3 hdim k hfin
  classical
  -- covers of finite sets of cells
  have step : ∀ s : Finset (Cells C), ∃ G : Fin k → Subcomplex C,
      (∀ i, IsAsphericalSpace (G i).carrier) ∧
      ∀ p ∈ s, ∃ i, openCell (C := C) p.1 p.2 ⊆ (G i).carrier := by
    intro s
    obtain ⟨T, hT, hsT, hfull⟩ := hull_set (C := C) (s : Set (Cells C)) s.finite_toSet
    have sT : Sat C (Un C T) := sat_of_full hfull
    obtain ⟨G, hG, hU⟩ := hfin sT.toSub (finite_toSub hT sT)
    refine ⟨G, hG, fun p hp => ?_⟩
    obtain ⟨z, hz⟩ := openCell_ne (C := C) p.1 p.2
    have hzT : z ∈ Un C T := ⟨p, hsT (Finset.mem_coe.2 hp), hz⟩
    have hzG : z ∈ ⋃ i, (G i).carrier := by
      rw [hU]
      exact hzT
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hzG
    exact ⟨i, (sat_sub (G i)).2.2 p.1 p.2 ⟨z, hz, hi⟩⟩
  choose G hG hcov using step
  -- the limit classes
  obtain ⟨V, hV⟩ : ∃ V : Ultrafilter (Finset (Cells C)),
      (V : Filter (Finset (Cells C))) ≤ Filter.atTop :=
    ⟨Ultrafilter.of Filter.atTop, Ultrafilter.of_le _⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin k → Set (Cells C), ∀ i p, p ∈ T i ↔
      ∀ᶠ s in (V : Filter (Finset (Cells C))),
        openCell (C := C) p.1 p.2 ⊆ (G s i).carrier :=
    ⟨fun i => {p | ∀ᶠ s in (V : Filter (Finset (Cells C))),
        openCell (C := C) p.1 p.2 ⊆ (G s i).carrier}, fun i p => Iff.rfl⟩
  have Tfull : ∀ i, Full C (T i) := by
    intro i p hp x hx
    obtain ⟨Q, _, hQ⟩ := closedCell_finite (C := C) p.1 p.2
    obtain ⟨q, _, hxq, _⟩ := hQ x hx
    refine ⟨q, (hT i q).2 ?_, hxq⟩
    exact ((hT i p).1 hp).mono fun s hs =>
      (sat_sub (G s i)).2.2 q.1 q.2 ⟨x, hxq, sat_closedCell (sat_sub (G s i)) hs hx⟩
  have Tcov : ∀ p : Cells C, ∃ i, p ∈ T i := by
    intro p
    by_contra hne
    have h1 : ∀ i, ∀ᶠ s in (V : Filter (Finset (Cells C))),
        ¬ openCell (C := C) p.1 p.2 ⊆ (G s i).carrier :=
      fun i => Ultrafilter.eventually_not.2 (fun h => hne ⟨i, (hT i p).2 h⟩)
    have h2 := Filter.eventually_all.2 h1
    have h3 : ∀ᶠ s in (V : Filter (Finset (Cells C))), p ∈ s :=
      ((Filter.eventually_ge_atTop ({p} : Finset (Cells C))).mono
        fun s hs => Finset.singleton_subset_iff.1 hs).filter_mono hV
    obtain ⟨s, hs1, hs2⟩ := (h2.and h3).exists
    obtain ⟨i, hi⟩ := hcov s p hs2
    exact hs1 i hi
  have Tkills : ∀ i, Kills (Un C (T i)) := by
    intro i n hn x hx f g hf hg hfb hgb
    have sT : Sat C (Un C (T i)) := sat_of_full (Tfull i)
    have hK : IsCompact (Set.range f ∪ Set.range g) :=
      (isCompact_range f.continuous).union (isCompact_range g.continuous)
    have hKU : Set.range f ∪ Set.range g ⊆ Un C (T i) := by
      rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact hf y
      · exact hg y
    have hfinK : (Meets C (Set.range f ∪ Set.range g)).Finite :=
      compact_finite_cells hK (hKU.trans sT.2.1)
    have hsub : ∀ p ∈ Meets C (Set.range f ∪ Set.range g), p ∈ T i := by
      rintro ⟨m, j⟩ ⟨z, hz, hzK⟩
      obtain ⟨⟨l, c⟩, hq, hzq⟩ := hKU hzK
      have e : (⟨m, j⟩ : Cells C) = ⟨l, c⟩ := cell_unique hz hzq
      rw [e]
      exact hq
    have ev : ∀ᶠ s in (V : Filter (Finset (Cells C))),
        ∀ p ∈ Meets C (Set.range f ∪ Set.range g),
          openCell (C := C) p.1 p.2 ⊆ (G s i).carrier :=
      (Filter.eventually_all_finite hfinK).2 (fun p hp => (hT i p).1 (hsub p hp))
    obtain ⟨s, hs⟩ := ev.exists
    have hKG : Set.range f ∪ Set.range g ⊆ (G s i).carrier := by
      intro z hz
      obtain ⟨m, j, hj⟩ := exists_cell (sT.2.1 (hKU hz))
      exact hs ⟨m, j⟩ ⟨z, hj, hz⟩ hj
    have kW : Kills (Un C (T i) ∩ (G s i).carrier) :=
      heredity hyp hdim (sat_inter sT (sat_sub (G s i))) (sat_sub (G s i))
        Set.inter_subset_right (kills_of_aspherical (hG s i))
    have hxK : x ∈ Set.range f ∪ Set.range g :=
      Or.inl ⟨fun _ => 0, hfb _ (zero_mem_boundary hn)⟩
    obtain ⟨H, hH, h0, h1, hb⟩ := kW n hn x ⟨hx, hKG hxK⟩ f g
      (fun y => ⟨hf y, hKG (Or.inl ⟨y, rfl⟩)⟩)
      (fun y => ⟨hg y, hKG (Or.inr ⟨y, rfl⟩)⟩) hfb hgb
    exact ⟨H, fun p => (hH p).1, h0, h1, hb⟩
  -- give each 2-cell to the first class containing it
  obtain ⟨R, hR⟩ : ∃ R : Fin k → Set (Cells C), ∀ i p, p ∈ R i ↔
      (p ∈ T i ∧ (p.1 = 2 → ∀ l, l < i → p ∉ T l)) :=
    ⟨fun i => {p | p ∈ T i ∧ (p.1 = 2 → ∀ l, l < i → p ∉ T l)}, fun i p => Iff.rfl⟩
  have Rfull : ∀ i, Full C (R i) := by
    intro i p hp x hx
    obtain ⟨Q, _, hQ⟩ := closedCell_finite (C := C) p.1 p.2
    obtain ⟨q, _, hxq, hq⟩ := hQ x hx
    rcases hq with hq | hq
    · have hq' : q = p := hq
      rw [hq'] at hxq
      exact ⟨p, hp, hxq⟩
    · obtain ⟨r, hr, hxr⟩ := Tfull i p ((hR i p).1 hp).1 x hx
      have e : r = q := cell_unique hxr hxq
      have hqT : q ∈ T i := by
        rw [← e]
        exact hr
      have hp2 : p.1 ≤ 2 := by
        by_contra hgt
        exact (hdim p.1 (by omega)).false p.2
      have hq2 : ¬ q.1 = 2 := by omega
      exact ⟨q, (hR i q).2 ⟨hqT, fun h => absurd h hq2⟩, hxq⟩
  have Rcov : ∀ p : Cells C, ∃ i, p ∈ R i := by
    intro p
    have hex : ∃ m : ℕ, ∃ h : m < k, p ∈ T ⟨m, h⟩ := by
      obtain ⟨i, hi⟩ := Tcov p
      exact ⟨i.1, i.2, hi⟩
    obtain ⟨h, hi⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, h⟩, (hR _ p).2 ⟨hi, ?_⟩⟩
    intro _ l hl hpl
    exact Nat.find_min hex (Fin.lt_def.1 hl) ⟨l.2, hpl⟩
  have sR : ∀ i, Sat C (Un C (R i)) := fun i => sat_of_full (Rfull i)
  have Rkills : ∀ i, Kills (Un C (R i)) := by
    intro i
    refine heredity hyp hdim (sR i) (sat_of_full (Tfull i)) ?_ (Tkills i)
    rintro x ⟨q, hq, hxq⟩
    exact ⟨q, ((hR i q).1 hq).1, hxq⟩
  refine ⟨fun i => (sR i).toSub, fun i => aspherical_of_kills (Rkills i), ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact (sR i).2.1 hi
    · intro x hx
      obtain ⟨n, j, hj⟩ := exists_cell hx
      obtain ⟨i, hi⟩ := Rcov ⟨n, j⟩
      have hm : x ∈ Un C (R i) := ⟨⟨n, j⟩, hi, hj⟩
      exact Set.mem_iUnion.2 ⟨i, hm⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro c hci hcj
    have h1 : openCell (C := C) 2 c ⊆ Un C (R i) := hci
    have h2 : openCell (C := C) 2 c ⊆ Un C (R j) := hcj
    have m1 := (hR i _).1 (mem_of_sub h1)
    have m2 := (hR j _).1 (mem_of_sub h2)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact m2.2 rfl i hlt m1.1
    · exact m1.2 rfl j hlt m2.1
