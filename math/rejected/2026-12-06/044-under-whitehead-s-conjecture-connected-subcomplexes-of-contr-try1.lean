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

/-- `Y` contracts onto each of its points by a homotopy fixing that point throughout. -/
def PointedContractible (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∃ H : C(unitInterval × Y, Y),
    (∀ p, H (0, p) = p) ∧ (∀ p, H (1, p) = y) ∧ ∀ t, H (t, y) = y

/-- Every connected subcomplex of a nonempty contractible CW complex of dimension
at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    C.Nonempty → PointedContractible C →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem isConnected_of_pc {X : Type*} [TopologicalSpace X] {C : Set X}
    (hne : C.Nonempty) (h : PointedContractible C) : IsConnected C := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨H, h0, h1, _⟩ := h ⟨c, hc⟩
  have hj : ∀ a : C, Joined a ⟨c, hc⟩ := fun a =>
    ⟨{ toFun := fun t => H (t, a)
       continuous_toFun := by fun_prop
       source' := h0 a
       target' := h1 a }⟩
  have : PathConnectedSpace C := ⟨⟨⟨c, hc⟩⟩, fun a b => (hj a).trans (hj b).symm⟩
  exact isConnected_iff_connectedSpace.mpr inferInstance

theorem aspherical_of_pc {Y : Type*} [TopologicalSpace Y]
    (h : PointedContractible Y) : IsAsphericalSpace Y := by
  intro n _ y
  obtain ⟨H, h0, h1, hy⟩ := h y
  have hom : ∀ p : GenLoop (Fin n) Y y,
      ContinuousMap.HomotopicRel p.1 (ContinuousMap.const _ y) (Cube.boundary (Fin n)) := by
    intro p
    refine ⟨{ toFun := fun ts => H (ts.1, p.1 ts.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun s => h0 (p.1 s)
              map_one_left := fun s => h1 (p.1 s)
              prop' := ?_ }⟩
    intro t s hs
    have e : p.1 s = y := p.2 s hs
    first
      | (change H (t, p.1 s) = p.1 s
         rw [e]
         exact hy t)
      | (change H (t, p.1 s) = p.1 s ∧ H (t, p.1 s) = y
         rw [e]
         exact ⟨hy t, hy t⟩)
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound ((hom p).trans (hom q).symm)

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hne hcon E hE
  exact hyp X C hdim (isConnected_of_pc hne hcon) (aspherical_of_pc hcon) E hE
