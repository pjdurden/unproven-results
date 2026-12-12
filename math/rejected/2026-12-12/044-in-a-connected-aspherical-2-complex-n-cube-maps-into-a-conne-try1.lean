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

/-- In a connected aspherical CW complex of dimension at most 2, any two maps of the
n-cube (n ≥ 2) into a connected subcomplex that send the cube's boundary to a common
point are homotopic within the subcomplex, relative to the boundary. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ n : ℕ, 2 ≤ n → ∀ e : E.carrier, ∀ f g : GenLoop (Fin n) E.carrier e,
      ContinuousMap.HomotopicRel f.1 g.1 (Cube.boundary (Fin n))

-- @@ Proof
open Topology Topology.RelCWComplex

theorem main : Hypothesis → Result := by
  intro h X _ _ C _ hdim hconn hasph E hE n hn e f g
  have hs : Subsingleton (HomotopyGroup (Fin n) E.carrier e) :=
    h X C hdim hconn hasph E hE n hn e
  have key : (Quotient.mk (GenLoop.Homotopic.setoid (Fin n) e) f :
      HomotopyGroup (Fin n) E.carrier e) = Quotient.mk _ g :=
    @Subsingleton.elim _ hs _ _
  exact Quotient.exact key
