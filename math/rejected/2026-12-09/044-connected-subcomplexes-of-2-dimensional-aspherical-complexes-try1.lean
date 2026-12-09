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

/-- Hereditary asphericity of connected subcomplexes of a 2-dimensional aspherical
CW complex: every connected subcomplex `E` is again a CW complex of dimension at
most 2, it is aspherical, and every connected subcomplex of `E` (for its induced
CW structure) is aspherical as well. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
      (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell (E : Set X) n)) ∧
      IsAsphericalSpace E.carrier ∧
      ∀ F : Subcomplex (E : Set X), IsConnected F.carrier → IsAsphericalSpace F.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro X _ _ C _ hdim hconn hasph E hE
  have hEasph : IsAsphericalSpace E.carrier := hyp X C hdim hconn hasph E hE
  have hEdim : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell (E : Set X) n) := by
    intro n hn
    refine ⟨fun x => ?_⟩
    have x' : E.I n := x
    exact (hdim n hn).false x'.1
  refine ⟨hEdim, hEasph, ?_⟩
  intro F hF
  refine hyp X (E : Set X) ?_ hE hEasph F hF
  intro n hn
  refine ⟨fun x => ?_⟩
  have x' : E.I n := x
  exact (hdim n hn).false x'.1
