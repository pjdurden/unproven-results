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

/-- `Y` is nonempty and contracts onto each of its points by a homotopy fixing that point. -/
def StronglyContractible (Y : Type*) [TopologicalSpace Y] : Prop :=
  Nonempty Y ∧ ∀ y : Y, ∃ H : C(unitInterval × Y, Y),
    (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = y) ∧ ∀ t, H (t, y) = y

/-- Every connected subcomplex of a strongly contractible CW complex of dimension
at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    StronglyContractible C →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem connectedSpace_of_strongContr {Y : Type*} [TopologicalSpace Y]
    (h : StronglyContractible Y) : ConnectedSpace Y := by
  obtain ⟨⟨y⟩, hc⟩ := h
  obtain ⟨H, h0, h1, -⟩ := hc y
  have key : ∀ x : Y, Nonempty (Path x y) := fun x =>
    ⟨{ toFun := fun t => H (t, x)
       continuous_toFun := by fun_prop
       source' := h0 x
       target' := h1 x }⟩
  haveI : PathConnectedSpace Y :=
    ⟨⟨y⟩, fun a b => Joined.trans (key a) (Joined.symm (key b))⟩
  infer_instance

theorem homotopicRel_const_of_contr {Y : Type*} [TopologicalSpace Y] {n : ℕ} {y : Y}
    (H : C(unitInterval × Y, Y)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = y)
    (hy : ∀ t, H (t, y) = y) (p : C(Fin n → unitInterval, Y))
    (hp : ∀ z ∈ Cube.boundary (Fin n), p z = y) :
    p.HomotopicRel (ContinuousMap.const _ y) (Cube.boundary (Fin n)) :=
  ⟨{ toFun := fun q => H (q.1, p q.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun x => h0 (p x)
     map_one_left := fun x => h1 (p x)
     prop' := fun t x hx => by
       show H (t, p x) = p x
       rw [hp x hx, hy] }⟩

theorem aspherical_of_strongContr {Y : Type*} [TopologicalSpace Y]
    (h : StronglyContractible Y) : IsAsphericalSpace Y := by
  intro n _ y
  obtain ⟨H, h0, h1, hy⟩ := h.2 y
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_⟩
  exact (homotopicRel_const_of_contr H h0 h1 hy p.1 p.2).trans
    (homotopicRel_const_of_contr H h0 h1 hy q.1 q.2).symm

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hcon E hE
  have hC : IsConnected C :=
    isConnected_iff_connectedSpace.mpr (connectedSpace_of_strongContr hcon)
  exact hyp X C hdim hC (aspherical_of_strongContr hcon) E hE
