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

/-- In a connected aspherical CW complex of dimension at most 2, every connected
subcomplex of a connected subcomplex (with its induced CW structure) is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
      ∀ F : Subcomplex (E : Set X), IsConnected F.carrier → IsAsphericalSpace F.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hconn hasph E hE F hF
  -- Step 1: E is aspherical.
  have hEasph : IsAsphericalSpace E.carrier := hyp X C hdim hconn hasph E hE
  -- Step 2: E has no cells above dimension 2.
  have hEdim : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell (E : Set X) n) := by
    intro n hn
    refine ⟨fun j => ?_⟩
    have h := hdim n hn
    first
      | exact h.elim j.1
      | exact h.elim (Subtype.val j)
      | (obtain ⟨k, _⟩ := j; exact h.elim k)
  -- Step 3: apply the hypothesis to E with its induced CW structure.
  exact hyp X (E : Set X) hEdim hE hEasph F hF
