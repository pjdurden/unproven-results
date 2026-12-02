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

/-- In a connected aspherical CW complex of dimension at most 2, every subcomplex,
connected or not, is aspherical at every one of its points. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

section CellStuff

variable {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

lemma wild_isPreconnected_openCell (n : ℕ) (j : RelCWComplex.cell C n) :
    IsPreconnected (RelCWComplex.openCell n j) := by
  have hc : ContinuousOn (RelCWComplex.map n j) (Metric.closedBall 0 1) :=
    RelCWComplex.continuousOn n j
  exact (convex_ball (0 : Fin n → ℝ) 1).isPreconnected.image _
    (hc.mono Metric.ball_subset_closedBall)

lemma wild_union (E : Subcomplex C) :
    (∅ : Set X) ∪ ⋃ (n : ℕ) (j : E.I n), RelCWComplex.openCell n (j : RelCWComplex.cell C n)
      = E.carrier :=
  E.union'

lemma wild_exists_cell (E : Subcomplex C) {x : X} (hx : x ∈ E.carrier) :
    ∃ n, ∃ j ∈ E.I n, x ∈ RelCWComplex.openCell n j := by
  rw [← wild_union E, Set.mem_union] at hx
  rcases hx with hx | hx
  · simp at hx
  · rw [Set.mem_iUnion] at hx
    obtain ⟨n, hx⟩ := hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨j, hxj⟩ := hx
    exact ⟨n, j.1, j.2, hxj⟩

lemma wild_openCell_subset (E : Subcomplex C) {n : ℕ} {j : RelCWComplex.cell C n}
    (hj : j ∈ E.I n) : RelCWComplex.openCell n j ⊆ E.carrier := by
  intro z hz
  rw [← wild_union E]
  apply Set.mem_union_right
  rw [Set.mem_iUnion]
  refine ⟨n, ?_⟩
  rw [Set.mem_iUnion]
  exact ⟨⟨j, hj⟩, hz⟩

lemma wild_isClosed_component (E : Subcomplex C) (y : X) (hy : y ∈ E.carrier) :
    IsClosed (connectedComponentIn E.carrier y) := by
  have hE : IsClosed E.carrier := E.closed'
  apply isClosed_of_closure_subset
  have h1 : closure (connectedComponentIn E.carrier y) ⊆ E.carrier :=
    closure_minimal (connectedComponentIn_subset _ _) hE
  exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hy)) h1

/-- The connected component of a point inside a subcomplex, as a subcomplex. -/
def componentSub (E : Subcomplex C) (y : X) (hy : y ∈ E.carrier) : Subcomplex C where
  carrier := connectedComponentIn E.carrier y
  I := fun n => {j | j ∈ E.I n ∧ RelCWComplex.openCell n j ⊆ connectedComponentIn E.carrier y}
  closed' := wild_isClosed_component E y hy
  union' := by
    apply Set.Subset.antisymm
    · apply Set.union_subset (Set.empty_subset _)
      intro x hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨n, hx⟩ := hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨j, hxj⟩ := hx
      have hj := j.2
      exact hj.2 hxj
    · intro x hx
      have hxE : x ∈ E.carrier := connectedComponentIn_subset _ _ hx
      obtain ⟨n, j, hj, hxj⟩ := wild_exists_cell E hxE
      have hcell : RelCWComplex.openCell n j ⊆ connectedComponentIn E.carrier y := by
        have h2 := (wild_isPreconnected_openCell n j).subset_connectedComponentIn hxj
          (wild_openCell_subset E hj)
        rwa [← connectedComponentIn_eq hx] at h2
      apply Set.mem_union_right
      rw [Set.mem_iUnion]
      refine ⟨n, ?_⟩
      rw [Set.mem_iUnion]
      exact ⟨⟨j, ⟨hj, hcell⟩⟩, hxj⟩

lemma componentSub_isConnected (E : Subcomplex C) (y : X) (hy : y ∈ E.carrier) :
    IsConnected (componentSub E y hy).carrier := by
  show IsConnected (connectedComponentIn E.carrier y)
  exact ⟨⟨y, mem_connectedComponentIn hy⟩, isPreconnected_connectedComponentIn⟩

end CellStuff

/-- Higher homotopy groups only see the connected component of the basepoint. -/
lemma subsingleton_of_component {Y : Type*} [TopologicalSpace Y] {B : Set Y} {y : Y}
    (hy : y ∈ B) (n : ℕ) (hn : 1 ≤ n)
    (hK : Subsingleton (HomotopyGroup (Fin n) (connectedComponentIn B y)
      (⟨y, mem_connectedComponentIn hy⟩ : connectedComponentIn B y))) :
    Subsingleton (HomotopyGroup (Fin n) B (⟨y, hy⟩ : B)) := by
  have hKB : connectedComponentIn B y ⊆ B := connectedComponentIn_subset _ _
  have hbd : (fun _ => 0 : Fin n → unitInterval) ∈ Cube.boundary (Fin n) :=
    ⟨⟨0, by omega⟩, Or.inl rfl⟩
  have hland : ∀ γ : GenLoop (Fin n) B ⟨y, hy⟩, ∀ z,
      ((γ.1 z : B) : Y) ∈ connectedComponentIn B y := by
    intro γ z
    have hpre : IsPreconnected (Set.range fun w => ((γ.1 w : B) : Y)) :=
      isPreconnected_range (continuous_subtype_val.comp γ.1.continuous)
    have hy0 : ((γ.1 (fun _ => 0) : B) : Y) = y :=
      congrArg Subtype.val (GenLoop.boundary γ _ hbd)
    have hsub : Set.range (fun w => ((γ.1 w : B) : Y)) ⊆ B := by
      rintro _ ⟨w, rfl⟩
      exact (γ.1 w).2
    have h3 := hpre.subset_connectedComponentIn ⟨fun _ => 0, hy0⟩ hsub
    exact h3 ⟨z, rfl⟩
  let lift : GenLoop (Fin n) B ⟨y, hy⟩ →
      GenLoop (Fin n) (connectedComponentIn B y) ⟨y, mem_connectedComponentIn hy⟩ :=
    fun γ => ⟨⟨fun z => ⟨((γ.1 z : B) : Y), hland γ z⟩,
        (continuous_subtype_val.comp γ.1.continuous).subtype_mk _⟩, by
        intro z hz
        have hb : γ z = ⟨y, hy⟩ := GenLoop.boundary γ z hz
        apply Subtype.ext
        exact congrArg (fun p : B => (p : Y)) hb⟩
  constructor
  intro a b
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
  obtain ⟨δ, rfl⟩ := Quotient.exists_rep b
  have h : (Quotient.mk _ (lift γ) : HomotopyGroup (Fin n) (connectedComponentIn B y)
      (⟨y, mem_connectedComponentIn hy⟩ : connectedComponentIn B y)) = Quotient.mk _ (lift δ) :=
    @Subsingleton.elim _ hK _ _
  have hh : GenLoop.Homotopic (lift γ) (lift δ) := Quotient.exact h
  obtain ⟨F⟩ := hh
  apply Quotient.sound
  first
    | show GenLoop.Homotopic γ δ
    | skip
  refine ⟨{ toFun := fun p => ⟨(F p).1, hKB (F p).2⟩
            continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
            map_zero_left := by
              intro z
              apply Subtype.ext
              show ((F (0, z)).1 : Y) = ((γ.1 z : B) : Y)
              rw [ContinuousMap.HomotopyWith.apply_zero]
              rfl
            map_one_left := by
              intro z
              apply Subtype.ext
              show ((F (1, z)).1 : Y) = ((δ.1 z : B) : Y)
              rw [ContinuousMap.HomotopyWith.apply_one]
              rfl
            prop' := by
              intro t z hz
              apply Subtype.ext
              show ((F (t, z)).1 : Y) = ((γ.1 z : B) : Y)
              first
                | rw [ContinuousMap.HomotopyRel.eq_fst F t hz]
                | rw [F.eq_fst t hz]
              rfl }⟩

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  unfold Result
  intro X _ _ C _ hdim hC hasph E
  unfold IsAsphericalSpace
  intro n hn y
  obtain ⟨y, hy⟩ := y
  have hK := h X C hdim hC hasph (componentSub E y hy) (componentSub_isConnected E y hy) n hn
    ⟨y, mem_connectedComponentIn hy⟩
  exact subsingleton_of_component hy n (by omega) hK

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result at hR
  unfold Hypothesis
  intro X _ _ C _ hdim hC hasph E _
  exact hR X C hdim hC hasph E
