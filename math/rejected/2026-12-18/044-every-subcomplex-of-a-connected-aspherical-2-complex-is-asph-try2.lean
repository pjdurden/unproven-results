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

/-- Every subcomplex (connected or not) of a connected aspherical CW complex of
dimension at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem cc_sub {X : Type*} [TopologicalSpace X] (F : Set X) (x : X) :
    connectedComponentIn F x ⊆ F :=
  connectedComponentIn_subset F x

theorem openCell_isPreconnected {X : Type} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (n : ℕ) (j : RelCWComplex.cell C n) : IsPreconnected (openCell (C := C) n j) := by
  have h2 := (RelCWComplex.continuousOn n j).mono Metric.ball_subset_closedBall
  exact (convex_ball (0 : Fin n → ℝ) 1).isPreconnected.image _ h2

theorem cc_isClosed {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F)
    {y : X} (hy : y ∈ F) : IsClosed (connectedComponentIn F y) := by
  apply isClosed_of_closure_subset
  have h1 : IsPreconnected (closure (connectedComponentIn F y)) :=
    isPreconnected_connectedComponentIn.closure
  refine h1.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hy)) ?_
  exact closure_minimal (cc_sub F y) hF

/-- The connected component of a point inside a subcomplex, as a subcomplex. -/
def componentSubcomplex {X : Type} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (E : Subcomplex C) (y : X) (hy : y ∈ E.carrier) : Subcomplex C where
  carrier := connectedComponentIn E.carrier y
  I := fun n => {j | j ∈ E.I n ∧ openCell (C := C) n j ⊆ connectedComponentIn E.carrier y}
  closed' := cc_isClosed E.closed' hy
  union' := by
    have hE := E.union'
    rw [Set.empty_union] at hE ⊢
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n => Set.iUnion_subset fun j => j.2.2
    · intro x hx
      have hxE : x ∈ E.carrier := cc_sub _ _ hx
      rw [← hE] at hxE
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxE
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hn
      have hsubE : openCell (C := C) n j.1 ⊆ E.carrier := by
        intro z hz
        rw [← hE]
        exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨j, hz⟩⟩
      have hsub : openCell (C := C) n j.1 ⊆ connectedComponentIn E.carrier y := by
        rw [connectedComponentIn_eq hx]
        exact (openCell_isPreconnected (C := C) n j.1).subset_connectedComponentIn hj hsubE
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨⟨j.1, ⟨j.2, hsub⟩⟩, hj⟩⟩

theorem subsingleton_homotopyGroup_of_subset {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hST : S ⊆ T) (N : Type*) (y : T) (hy : (y : X) ∈ S)
    (hS : Subsingleton (HomotopyGroup N S ⟨y.1, hy⟩))
    (hmem : ∀ γ : GenLoop N T y, ∀ t, ((γ.1 t : T) : X) ∈ S) :
    Subsingleton (HomotopyGroup N T y) := by
  let ι : C(S, T) := ⟨fun s => ⟨s.1, hST s.2⟩, continuous_subtype_val.subtype_mk _⟩
  let lift : GenLoop N T y → GenLoop N S ⟨y.1, hy⟩ := fun γ =>
    ⟨⟨fun t => ⟨(γ.1 t).1, hmem γ t⟩,
      (continuous_subtype_val.comp γ.1.continuous).subtype_mk _⟩,
     fun t ht => Subtype.ext
        (congrArg Subtype.val ((γ.2 : ∀ s ∈ Cube.boundary N, γ.1 s = y) t ht) :
          ((γ.1 t : T) : X) = (y : X))⟩
  have hcomp : ∀ γ : GenLoop N T y, ι.comp (lift γ).1 = γ.1 := fun γ => by
    ext t
    rfl
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun γ δ => ?_⟩
  have hq : (Quotient.mk (GenLoop.Homotopic.setoid N (⟨y.1, hy⟩ : S)) (lift γ)) =
      Quotient.mk _ (lift δ) := @Subsingleton.elim (HomotopyGroup N S ⟨y.1, hy⟩) hS _ _
  have hh : GenLoop.Homotopic (lift γ) (lift δ) := Quotient.exact hq
  obtain ⟨F⟩ := hh
  apply Quotient.sound
  have h2 : (ι.comp (lift γ).1).HomotopicRel (ι.comp (lift δ).1) (Cube.boundary N) :=
    ⟨F.compContinuousMap ι⟩
  rw [hcomp γ, hcomp δ] at h2
  exact h2

theorem main : Hypothesis → Result := by
  intro h X _ _ C _ hdim hC hasph E n hn y
  let K : Subcomplex C := componentSubcomplex E y.1 y.2
  have hKc : IsConnected K.carrier :=
    ⟨⟨y.1, mem_connectedComponentIn y.2⟩, isPreconnected_connectedComponentIn⟩
  have hK := h X C hdim hC hasph K hKc n hn ⟨y.1, mem_connectedComponentIn y.2⟩
  have : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have : PreconnectedSpace (Fin n → unitInterval) := ⟨by
    have := isPreconnected_univ_pi
      (fun _ : Fin n => (isPreconnected_univ : IsPreconnected (Set.univ : Set unitInterval)))
    rwa [Set.pi_univ] at this⟩
  have hmem : ∀ γ : GenLoop (Fin n) E.carrier y, ∀ t,
      ((γ.1 t : E.carrier) : X) ∈ K.carrier := by
    intro γ t
    have hb : ∀ s ∈ Cube.boundary (Fin n), γ.1 s = y := γ.2
    have h0 : (fun _ : Fin n => (0 : unitInterval)) ∈ Cube.boundary (Fin n) :=
      ⟨⟨0, by omega⟩, Or.inl rfl⟩
    have hpre : IsPreconnected
        (Set.range fun s : Fin n → unitInterval => ((γ.1 s : E.carrier) : X)) :=
      isPreconnected_range (continuous_subtype_val.comp γ.1.continuous)
    have hyr : (y : X) ∈
        Set.range fun s : Fin n → unitInterval => ((γ.1 s : E.carrier) : X) :=
      ⟨_, congrArg Subtype.val (hb _ h0)⟩
    have hsub : (Set.range fun s : Fin n → unitInterval => ((γ.1 s : E.carrier) : X))
        ⊆ E.carrier :=
      Set.range_subset_iff.2 fun s => (γ.1 s).2
    exact hpre.subset_connectedComponentIn hyr hsub ⟨t, rfl⟩
  exact subsingleton_homotopyGroup_of_subset (S := K.carrier) (T := E.carrier)
    (cc_sub E.carrier y.1) (Fin n) y (mem_connectedComponentIn y.2) hK hmem

theorem reverse : Result → Hypothesis := by
  intro h X _ _ C _ hd hc ha E _
  exact h X C hd hc ha E
