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

/-- If a 2-dimensional CW complex `C` is a retract of a connected aspherical space `Y`,
then every space `Z` that is a retract of a connected subcomplex `E` of `C` is aspherical. -/
def Result : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y], ConnectedSpace Y → IsAsphericalSpace Y →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    ∀ (i : C(C, Y)) (r : C(Y, C)), (∀ c, r (i c) = c) →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ (Z : Type) [TopologicalSpace Z] (j : C(Z, E.carrier)) (s : C(E.carrier, Z)),
      (∀ z, s (j z) = z) → IsAsphericalSpace Z

-- @@ Proof
open Topology Topology.RelCWComplex

/-- Push a generalized loop forward along a continuous map. -/
def pushLoop {N Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A] {a : A}
    (i : C(A, Y)) (γ : GenLoop N A a) : GenLoop N Y (i a) :=
  ⟨i.comp γ.1, fun t ht => congrArg i (GenLoop.boundary γ t ht)⟩

/-- A retract of an aspherical space is aspherical. -/
theorem aspherical_of_retract {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (i : C(A, Y)) (r : C(Y, A)) (hri : ∀ a, r (i a) = a)
    (hY : IsAsphericalSpace Y) : IsAsphericalSpace A := by
  intro n hn a
  refine ⟨fun p q => ?_⟩
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep p
  obtain ⟨δ, rfl⟩ := Quotient.exists_rep q
  apply Quotient.sound
  have hs : (Quotient.mk _ (pushLoop i γ) : HomotopyGroup (Fin n) Y (i a)) =
      (Quotient.mk _ (pushLoop i δ) : HomotopyGroup (Fin n) Y (i a)) :=
    @Subsingleton.elim _ (hY n hn (i a)) _ _
  have h' : ContinuousMap.HomotopicRel (i.comp γ.1) (i.comp δ.1)
      (Cube.boundary (Fin n)) := Quotient.exact hs
  obtain ⟨H⟩ := h'
  have K := H.compContinuousMap r
  have e1 : r.comp (i.comp γ.1) = γ.1 := ContinuousMap.ext fun t => hri (γ.1 t)
  have e2 : r.comp (i.comp δ.1) = δ.1 := ContinuousMap.ext fun t => hri (δ.1 t)
  rw [e1, e2] at K
  exact (Nonempty.intro K : ContinuousMap.HomotopicRel γ.1 δ.1 (Cube.boundary (Fin n)))

theorem main : Hypothesis → Result := by
  intro h Y _ hYc hYa X _ _ C _ hdim i r hri E hE Z _ j s hsj
  have hsurj : Function.Surjective r := fun c => ⟨i c, hri c⟩
  haveI hCc : ConnectedSpace C := by
    first
      | exact Function.Surjective.connectedSpace hsurj r.continuous
      | (have h1 : IsConnected (Set.range r) := isConnected_range r.continuous
         rw [hsurj.range_eq] at h1
         exact connectedSpace_iff_univ.mpr h1)
  have hCconn : IsConnected C := isConnected_iff_connectedSpace.mpr hCc
  have hCasph : IsAsphericalSpace C := aspherical_of_retract i r hri hYa
  have hEasph : IsAsphericalSpace E.carrier := h X C hdim hCconn hCasph E hE
  exact aspherical_of_retract j s hsj hEasph

theorem reverse : Result → Hypothesis := by
  intro h X _ _ C _ hdim hC hasph E hE
  haveI hCc : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC
  exact h (↥C) hCc hasph X C hdim (ContinuousMap.id _) (ContinuousMap.id _)
    (fun _ => rfl) E hE (↥E.carrier) (ContinuousMap.id _) (ContinuousMap.id _)
    (fun _ => rfl)
