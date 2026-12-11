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

/-- A connected aspherical CW complex of dimension at most 2. -/
def IsAsph2Complex {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] : Prop :=
  (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) ∧ IsConnected C ∧ IsAsphericalSpace C

/-- Connected aspherical 2-complexes are closed under passing to connected subcomplexes
(with their induced CW structure), and this closure can be iterated. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    IsAsph2Complex C →
    ∀ E : Subcomplex C, IsConnected (E : Set X) →
      IsAsph2Complex (E : Set X) ∧
      ∀ F : Subcomplex (E : Set X), IsConnected (F : Set X) → IsAsph2Complex (F : Set X)

-- @@ Proof
open Topology Topology.RelCWComplex

theorem main : Hypothesis → Result := by
  intro H X _ _ C _ hC E hE
  obtain ⟨hdim, hconn, hasph⟩ := hC
  have hEdim : ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell (E : Set X) n) := by
    intro n hn
    exact ⟨fun e => (hdim n hn).false e.1⟩
  have hEasph : IsAsphericalSpace (E : Set X) := H X C hdim hconn hasph E hE
  refine ⟨⟨hEdim, hE, hEasph⟩, ?_⟩
  intro F hF
  refine ⟨?_, hF, ?_⟩
  · intro n hn
    exact ⟨fun f => (hEdim n hn).false f.1⟩
  · exact H X (E : Set X) hEdim hE hEasph F hF
