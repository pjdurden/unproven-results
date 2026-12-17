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

/-- In a connected aspherical CW complex of dimension at most 2, any subcomplex that is the
union of a family of connected subcomplexes sharing a common point is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ (ι : Type) (F : ι → Subcomplex C) (x : X),
      (∀ i, x ∈ (F i).carrier) →
      (∀ i, IsConnected (F i).carrier) →
      ∀ E : Subcomplex C, E.carrier = (⋃ i, (F i).carrier) → x ∈ E.carrier →
        IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem union_preconnected {X : Type} [TopologicalSpace X] {ι : Type}
    (s : ι → Set X) (x : X) (hx : ∀ i, x ∈ s i) (hs : ∀ i, IsPreconnected (s i)) :
    IsPreconnected (⋃ i, s i) := by
  first
  | exact isPreconnected_iUnion ⟨x, Set.mem_iInter.mpr hx⟩ hs
  | (rw [← Set.sUnion_range]
     exact isPreconnected_sUnion x (Set.range s)
       (by rintro _ ⟨i, rfl⟩; exact hx i)
       (by rintro _ ⟨i, rfl⟩; exact hs i))

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hconn hasph ι F x hx hF E hE hxE
  have hpre : IsPreconnected E.carrier := by
    rw [hE]
    exact union_preconnected (fun i => (F i).carrier) x hx (fun i => (hF i).isPreconnected)
  have hc : IsConnected E.carrier := ⟨⟨x, hxE⟩, hpre⟩
  exact hyp X C hdim hconn hasph E hc

theorem reverse : Result → Hypothesis := by
  intro hres X _ _ C _ hdim hconn hasph E hE
  obtain ⟨x, hx⟩ := hE.nonempty
  have hU : E.carrier = ⋃ _i : Unit, E.carrier := by
    first
    | exact (Set.iUnion_const _).symm
    | simp
  exact hres X C hdim hconn hasph Unit (fun _ => E) x (fun _ => hx) (fun _ => hE) E hU hx
