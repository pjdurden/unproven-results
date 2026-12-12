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

/-- Any space that is a retract of a connected subcomplex of a connected aspherical
CW complex of dimension at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, E.carrier)) (r : C(E.carrier, Y)),
      (∀ y, r (i y) = y) → IsAsphericalSpace Y

-- @@ Proof
open Topology Topology.RelCWComplex

/-- Push a generalized loop forward along a continuous map. -/
def loopComp {N Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y}
    (i : C(Y, Z)) (f : GenLoop N Y y) : GenLoop N Z (i y) :=
  ⟨i.comp f.1, by
    intro t ht
    have hf : ∀ t ∈ Cube.boundary N, f.1 t = y := f.2
    show i (f.1 t) = i y
    rw [hf t ht]⟩

theorem aspherical_of_retract {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (hZ : IsAsphericalSpace Z) (i : C(Y, Z)) (r : C(Z, Y)) (h : ∀ y, r (i y) = y) :
    IsAsphericalSpace Y := by
  intro n hn y
  constructor
  intro a b
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  have hq := @Subsingleton.elim (HomotopyGroup (Fin n) Z (i y)) (hZ n hn (i y))
    (Quotient.mk (GenLoop.Homotopic.setoid (Fin n) (i y)) (loopComp i f))
    (Quotient.mk (GenLoop.Homotopic.setoid (Fin n) (i y)) (loopComp i g))
  have hrel : ContinuousMap.HomotopicRel (i.comp f.1) (i.comp g.1)
      (Cube.boundary (Fin n)) := Quotient.exact hq
  obtain ⟨H⟩ := hrel
  have H2 : ContinuousMap.HomotopicRel (r.comp (i.comp f.1)) (r.comp (i.comp g.1))
      (Cube.boundary (Fin n)) := ⟨ContinuousMap.HomotopyRel.compContinuousMap H r⟩
  have e1 : r.comp (i.comp f.1) = f.1 := by
    ext t
    simp [h]
  have e2 : r.comp (i.comp g.1) = g.1 := by
    ext t
    simp [h]
  rw [e1, e2] at H2
  exact Quot.sound H2

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hconn hasph E hE Y _ i r h
  exact aspherical_of_retract (hyp X C hdim hconn hasph E hE) i r h

theorem reverse : Result → Hypothesis := by
  intro hres X _ _ C _ hdim hconn hasph E hE
  exact hres X C hdim hconn hasph E hE E.carrier (ContinuousMap.id _)
    (ContinuousMap.id _) (fun _ => rfl)
