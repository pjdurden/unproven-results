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

/-- In a connected CW complex of dimension at most 2, a nontrivial higher homotopy group
in a connected subcomplex forces a nontrivial higher homotopy group in the whole complex. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    (∃ n : ℕ, 2 ≤ n ∧ ∃ e : E.carrier, Nontrivial (HomotopyGroup (Fin n) E.carrier e)) →
    ∃ m : ℕ, 2 ≤ m ∧ ∃ c : C, Nontrivial (HomotopyGroup (Fin m) C c)

-- @@ Proof
open Topology Topology.RelCWComplex

theorem main : Hypothesis → Result := by
  intro h X tX hX C cX hdim hconn E hE hex
  obtain ⟨n, hn, e, hnt⟩ := hex
  by_contra hC
  have hasph : IsAsphericalSpace C := by
    intro m hm y
    by_contra hs
    exact hC ⟨m, hm, y, not_subsingleton_iff_nontrivial.mp hs⟩
  have hsub := h X C hdim hconn hasph E hE n hn e
  exact (not_nontrivial_iff_subsingleton.mpr hsub) hnt

theorem reverse : Result → Hypothesis := by
  intro r X tX hX C cX hdim hconn hasph E hE n hn e
  by_contra hs
  obtain ⟨m, hm, c, hc⟩ :=
    r X C hdim hconn E hE ⟨n, hn, e, not_subsingleton_iff_nontrivial.mp hs⟩
  exact (not_nontrivial_iff_subsingleton.mpr (hasph m hm c)) hc
