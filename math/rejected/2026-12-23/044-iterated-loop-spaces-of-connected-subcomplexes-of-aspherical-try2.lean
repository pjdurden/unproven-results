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

/-- For a connected subcomplex `E` of a connected aspherical CW complex of dimension at most 2,
every iterated loop space `Ω^{m+1}(E, e)` (maps from the `(m+1)`-cube, indexed by the nonzero
coordinates of `Fin (m+2)`, sending the boundary to `e`) has trivial fundamental group at the
constant loop. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ (m : ℕ) (e : E.carrier),
      Subsingleton
        (FundamentalGroup (GenLoop {j : Fin (m + 2) // j ≠ 0} E.carrier e) GenLoop.const)

-- @@ Proof
open Topology Topology.RelCWComplex

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hconn hasph E hE m e
  haveI hs : Subsingleton (HomotopyGroup (Fin (m + 2)) E.carrier e) :=
    hyp X C hdim hconn hasph E hE (m + 2) (by omega) e
  exact (homotopyGroupEquivFundamentalGroup (0 : Fin (m + 2)) :
    HomotopyGroup (Fin (m + 2)) E.carrier e ≃ _).symm.subsingleton

theorem reverse : Result → Hypothesis := by
  intro hres X _ _ C _ hdim hconn hasph E hE n hn e
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  haveI := hres X C hdim hconn hasph E hE m e
  exact (homotopyGroupEquivFundamentalGroup (0 : Fin (m + 2)) :
    HomotopyGroup (Fin (m + 2)) E.carrier e ≃ _).subsingleton
