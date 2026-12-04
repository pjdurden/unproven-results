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

/-- If Whitehead's conjecture holds: in a connected aspherical CW complex of dimension at
most 2, any product (finite or infinite) of connected subcomplexes is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C → IsAsphericalSpace C →
    ∀ (ι : Type) (E : ι → Subcomplex C), (∀ i, IsConnected (E i).carrier) →
      IsAsphericalSpace (∀ i, ↥(E i).carrier)

-- @@ Proof
open Topology Topology.RelCWComplex

theorem loop_null_of_subsingleton {N X : Type*} [TopologicalSpace X] {x : X}
    (h : Subsingleton (HomotopyGroup N X x)) (p : C(N → unitInterval, X))
    (hp : ∀ z ∈ Cube.boundary N, p z = x) :
    ContinuousMap.HomotopicRel p (ContinuousMap.const _ x) (Cube.boundary N) := by
  have e : (Quotient.mk (GenLoop.Homotopic.setoid N x) ⟨p, hp⟩ : HomotopyGroup N X x) =
      Quotient.mk (GenLoop.Homotopic.setoid N x) ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩ :=
    @Subsingleton.elim (HomotopyGroup N X x) h _ _
  exact Quotient.exact e

theorem subsingleton_of_null {N X : Type*} [TopologicalSpace X] {x : X}
    (h : ∀ p : C(N → unitInterval, X), (∀ z ∈ Cube.boundary N, p z = x) →
      ContinuousMap.HomotopicRel p (ContinuousMap.const _ x) (Cube.boundary N)) :
    Subsingleton (HomotopyGroup N X x) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  apply Quotient.sound
  exact (h p.1 p.2).trans (h q.1 q.2).symm

theorem pi_null {N ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {x : ∀ i, X i}
    (hX : ∀ i, Subsingleton (HomotopyGroup N (X i) (x i))) :
    Subsingleton (HomotopyGroup N (∀ i, X i) x) := by
  apply subsingleton_of_null
  intro p hp
  have hcomp : ∀ i, ContinuousMap.HomotopicRel
      ((⟨fun f => f i, continuous_apply i⟩ : C((∀ j, X j), X i)).comp p)
      (ContinuousMap.const _ (x i)) (Cube.boundary N) := fun i =>
    loop_null_of_subsingleton (hX i) _ (fun z hz => by
      show p z i = x i
      rw [hp z hz])
  have key : ContinuousMap.HomotopicRel _ _ (Cube.boundary N) :=
    ⟨ContinuousMap.HomotopyRel.pi fun i => Nonempty.some (hcomp i)⟩
  convert key using 1 <;> ext z i <;> rfl

theorem main : Hypothesis → Result := by
  intro hH
  unfold Result
  intro X _ _ C _ hdim hconn hasph ι E hE n hn z
  exact pi_null fun i => hH X C hdim hconn hasph (E i) (hE i) n hn (z i)
