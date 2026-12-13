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

/-- `Y` is cube-rigid: for `n ≥ 2`, any two maps of the `n`-cube into `Y` sending the boundary
to the basepoint `y` are homotopic relative to the boundary. -/
def CubesRigid (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ y : Y, ∀ p q : GenLoop (Fin n) Y y, GenLoop.Homotopic p q

def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    CubesRigid C →
    ∀ E : Subcomplex C, IsConnected E.carrier → CubesRigid E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem cubesRigid_iff (Y : Type*) [TopologicalSpace Y] :
    CubesRigid Y ↔ IsAsphericalSpace Y := by
  constructor
  · intro h n hn y
    refine ⟨fun a b => ?_⟩
    exact Quotient.inductionOn₂ (motive := fun a b => a = b) a b
      (fun p q => Quotient.sound (h n hn y p q))
  · intro h n hn y p q
    have e := @Subsingleton.elim (HomotopyGroup (Fin n) Y y) (h n hn y)
      (Quotient.mk _ p) (Quotient.mk _ q)
    exact Quotient.exact e

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hconn hC E hE
  exact (cubesRigid_iff _).2 (hyp X C hdim hconn ((cubesRigid_iff _).1 hC) E hE)

theorem reverse : Result → Hypothesis := by
  intro res X _ _ C _ hdim hconn hC E hE
  exact (cubesRigid_iff _).1 (res X C hdim hconn ((cubesRigid_iff _).2 hC) E hE)
