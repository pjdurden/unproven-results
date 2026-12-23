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

/-- Any two `n`-cube maps (`n ≥ 2`) into a connected subcomplex of a connected aspherical
CW complex of dimension at most 2 that send the cube's boundary to the same point are
homotopic relative to the boundary. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ n : ℕ, 2 ≤ n → ∀ (e : E.carrier) (f g : C(Fin n → unitInterval, E.carrier)),
      (∀ y ∈ Cube.boundary (Fin n), f y = e) →
      (∀ y ∈ Cube.boundary (Fin n), g y = e) →
      f.HomotopicRel g (Cube.boundary (Fin n))

-- @@ Proof
open Topology Topology.RelCWComplex

theorem main : Hypothesis → Result := by
  intro h X _ _ C _ hdim hconn hasph E hE n hn e f g hf hg
  haveI hs : Subsingleton (HomotopyGroup (Fin n) E.carrier e) :=
    h X C hdim hconn hasph E hE n hn e
  let a : HomotopyGroup (Fin n) E.carrier e := Quotient.mk _ ⟨f, hf⟩
  let b : HomotopyGroup (Fin n) E.carrier e := Quotient.mk _ ⟨g, hg⟩
  have key : a = b := Subsingleton.elim a b
  exact Quotient.exact key
