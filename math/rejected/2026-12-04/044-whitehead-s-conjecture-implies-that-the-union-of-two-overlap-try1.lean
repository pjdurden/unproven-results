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

/-- In a connected aspherical CW complex of dimension at most 2, the union of any two
connected subcomplexes that meet is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E F : Subcomplex C, IsConnected E.carrier → IsConnected F.carrier →
      (E.carrier ∩ F.carrier).Nonempty →
      IsAsphericalSpace (E.carrier ∪ F.carrier : Set X)

-- @@ Proof
open Topology Topology.RelCWComplex

/-- The union of two subcomplexes, as a subcomplex. -/
def unionSub {X : Type} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (E F : Subcomplex C) : Subcomplex C := by
  obtain ⟨cE, IE, hcE, huE⟩ := E
  obtain ⟨cF, IF, hcF, huF⟩ := F
  refine ⟨cE ∪ cF, fun n => IE n ∪ IF n, ?_, ?_⟩
  · first
    | exact hcE.union hcF
    | (rw [← huE, ← huF]
       ext x
       simp only [Set.mem_union, Set.mem_iUnion, Set.mem_empty_iff_false, false_or,
         Subtype.exists, exists_prop]
       first
       | (constructor
          · rintro ⟨n, a, ha | ha, hx⟩
            · exact Or.inl ⟨n, a, ha, hx⟩
            · exact Or.inr ⟨n, a, ha, hx⟩
          · rintro (⟨n, a, ha, hx⟩ | ⟨n, a, ha, hx⟩)
            · exact ⟨n, a, Or.inl ha, hx⟩
            · exact ⟨n, a, Or.inr ha, hx⟩)
       | aesop)
  · first
    | exact hcE.union hcF
    | (rw [← huE, ← huF]
       ext x
       simp only [Set.mem_union, Set.mem_iUnion, Set.mem_empty_iff_false, false_or,
         Subtype.exists, exists_prop]
       first
       | (constructor
          · rintro ⟨n, a, ha | ha, hx⟩
            · exact Or.inl ⟨n, a, ha, hx⟩
            · exact Or.inr ⟨n, a, ha, hx⟩
          · rintro (⟨n, a, ha, hx⟩ | ⟨n, a, ha, hx⟩)
            · exact ⟨n, a, Or.inl ha, hx⟩
            · exact ⟨n, a, Or.inr ha, hx⟩)
       | aesop)

theorem unionSub_carrier {X : Type} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (E F : Subcomplex C) : (unionSub E F).carrier = E.carrier ∪ F.carrier := by
  obtain ⟨cE, IE, hcE, huE⟩ := E
  obtain ⟨cF, IF, hcF, huF⟩ := F
  rfl

theorem main : Hypothesis → Result := by
  intro h X _ _ C _ hdim hconn hasph E F hE hF hEF
  obtain ⟨x, hxE, hxF⟩ := hEF
  have hU : IsConnected (unionSub E F).carrier := by
    rw [unionSub_carrier]
    first
    | exact IsConnected.union x hxE hxF hE hF
    | exact ⟨⟨x, Or.inl hxE⟩, IsPreconnected.union x hxE hxF hE.2 hF.2⟩
  have key := h X C hdim hconn hasph (unionSub E F) hU
  rw [unionSub_carrier] at key
  exact key

theorem reverse : Result → Hypothesis := by
  intro h X _ _ C _ hdim hconn hasph E hE
  have hne : (E.carrier ∩ E.carrier).Nonempty := by
    rw [Set.inter_self]
    exact hE.nonempty
  have key := h X C hdim hconn hasph E E hE hE hne
  rw [Set.union_self] at key
  exact key
