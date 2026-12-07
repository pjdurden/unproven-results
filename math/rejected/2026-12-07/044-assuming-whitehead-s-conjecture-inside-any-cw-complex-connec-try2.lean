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

/-- Inside an arbitrary CW complex `C`, if a connected subcomplex `F` of dimension at most 2
is aspherical, then every connected subcomplex `E` of `C` whose underlying set lies in `F`
is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
    (F E : Subcomplex C),
    (∀ n : ℕ, 2 < n → F.I n = ∅) →
    E.carrier ⊆ F.carrier →
    IsConnected F.carrier → IsAsphericalSpace F.carrier →
    IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

lemma mem_I_of_subset {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (E F : Subcomplex C) (hEF : E.carrier ⊆ F.carrier) (n : ℕ)
    (j : RelCWComplex.cell C n) (hj : j ∈ E.I n) : j ∈ F.I n := by
  have hx : (RelCWComplex.map (C := C) n j) 0 ∈ RelCWComplex.openCell (C := C) n j := by
    show _ ∈ (RelCWComplex.map (C := C) n j) '' Metric.ball 0 1
    exact Set.mem_image_of_mem _ (Metric.mem_ball_self one_pos)
  have hxE : (RelCWComplex.map (C := C) n j) 0 ∈ E.carrier := by
    rw [← E.union']
    exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩⟩)
  have hxF := hEF hxE
  rw [← F.union'] at hxF
  simp only [Set.empty_union, Set.mem_iUnion] at hxF
  obtain ⟨m, ⟨k, hk⟩, hxk⟩ := hxF
  by_contra hne'
  have hne : (⟨n, j⟩ : Σ n, RelCWComplex.cell C n) ≠ ⟨m, k⟩ := by
    intro heq
    cases heq
    exact hne' hk
  have hd : Disjoint (RelCWComplex.openCell (C := C) n j)
      (RelCWComplex.openCell (C := C) m k) := by
    first
    | exact RelCWComplex.pairwiseDisjoint' (C := C)
        (Set.mem_univ (⟨n, j⟩ : Σ n, RelCWComplex.cell C n)) (Set.mem_univ _) hne
    | exact RelCWComplex.pairwiseDisjoint (C := C)
        (Set.mem_univ (⟨n, j⟩ : Σ n, RelCWComplex.cell C n)) (Set.mem_univ _) hne
    | exact RelCWComplex.disjoint_openCell_of_ne hne
    | exact Set.disjoint_iff_inter_eq_empty.mpr (RelCWComplex.disjoint_openCell_of_ne hne)
  exact Set.disjoint_left.mp hd hx hxk

theorem main : Hypothesis → Result := by
  intro h X _ _ C _ F E hdim hEF hFc hFa hEc
  letI instF : CWComplex F.carrier := CWComplex.Subcomplex.instCWComplex F
  have hI : ∀ n (j : RelCWComplex.cell C n), j ∈ E.I n → j ∈ F.I n :=
    fun n j hj => mem_I_of_subset E F hEF n j hj
  have hdimF : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell F.carrier n) := by
    intro n hn
    refine ⟨fun j => ?_⟩
    obtain ⟨j, hj⟩ := j
    have hj' : j ∈ F.I n := hj
    rw [hdim n hn] at hj'
    simp at hj'
  let E' : Subcomplex F.carrier :=
    { carrier := E.carrier
      I := fun n => (Subtype.val : F.I n → RelCWComplex.cell C n) ⁻¹' E.I n
      closed' := E.closed'
      union' := by
        rw [Set.empty_union, ← E.union', Set.empty_union]
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨n, ⟨⟨j, hjF⟩, hj⟩, hx⟩
          exact ⟨n, ⟨j, hj⟩, hx⟩
        · rintro ⟨n, ⟨j, hj⟩, hx⟩
          exact ⟨n, ⟨(⟨j, hI n j hj⟩ : F.I n), hj⟩, hx⟩ }
  have hE'c : IsConnected E'.carrier := hEc
  have key := h X F.carrier hdimF hFc hFa E' hE'c
  exact key
