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

/-- Iterated hereditary asphericity: inside a connected aspherical CW complex of
dimension at most 2, every connected subcomplex of a connected subcomplex
(with its induced CW structure) is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ F : Subcomplex (E : Set X), IsConnected F.carrier →
      IsAsphericalSpace F.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem subcomplex_dim_le_two {X : Type} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C]
    (hdim : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n))
    (E : Subcomplex C) :
    ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell (E : Set X) n) := by
  intro n hn
  refine ⟨fun x => ?_⟩
  have hx : RelCWComplex.cell C n := (show (E.I n : Set (RelCWComplex.cell C n)) from x).1
  exact (hdim n hn).false hx

theorem main : Hypothesis → Result := by
  intro h X _ _ C _ hdim hconn hasph E hE F hF
  have hE' : IsAsphericalSpace E.carrier := h X C hdim hconn hasph E hE
  have hdimE : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell (E : Set X) n) :=
    subcomplex_dim_le_two C hdim E
  exact h X (E : Set X) hdimE hE hE' F hF
