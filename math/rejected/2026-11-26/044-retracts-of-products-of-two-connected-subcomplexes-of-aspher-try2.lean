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

/-- Every retract of a product `E₁ × E₂` of connected subcomplexes of connected, aspherical
CW complexes of dimension at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X₁ X₂ : Type) [TopologicalSpace X₁] [T2Space X₁] [TopologicalSpace X₂] [T2Space X₂]
    (C₁ : Set X₁) (C₂ : Set X₂) [CWComplex C₁] [CWComplex C₂],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C₁ n)) →
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C₂ n)) →
    IsConnected C₁ → IsConnected C₂ →
    IsAsphericalSpace C₁ → IsAsphericalSpace C₂ →
    ∀ (E₁ : Subcomplex C₁) (E₂ : Subcomplex C₂),
      IsConnected E₁.carrier → IsConnected E₂.carrier →
      ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, E₁.carrier × E₂.carrier))
        (r : C(E₁.carrier × E₂.carrier, Y)), (∀ y, r (i y) = y) → IsAsphericalSpace Y

-- @@ Proof
open Topology Topology.RelCWComplex

/-- Push a generalized loop forward along a continuous map. -/
def loopMap {N : Type*} {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A] {y : Y}
    (g : C(Y, A)) (p : GenLoop N Y y) : GenLoop N A (g y) :=
  ⟨g.comp (p : C(N → unitInterval, Y)), by
    intro t ht
    first
      | exact congrArg g (GenLoop.boundary p t ht)
      | exact congrArg g (p.2 t ht)⟩

theorem retract_prod_aspherical {Y A B : Type*} [TopologicalSpace Y] [TopologicalSpace A]
    [TopologicalSpace B] (hA : IsAsphericalSpace A) (hB : IsAsphericalSpace B)
    (i : C(Y, A × B)) (r : C(A × B, Y)) (hri : ∀ y, r (i y) = y) :
    IsAsphericalSpace Y := by
  intro n hn y
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  apply Quotient.sound
  have e1 := (hA n hn ((ContinuousMap.fst.comp i) y)).elim
    (Quotient.mk _ (loopMap (ContinuousMap.fst.comp i) p) :
      HomotopyGroup (Fin n) A ((ContinuousMap.fst.comp i) y))
    (Quotient.mk _ (loopMap (ContinuousMap.fst.comp i) q))
  have e2 := (hB n hn ((ContinuousMap.snd.comp i) y)).elim
    (Quotient.mk _ (loopMap (ContinuousMap.snd.comp i) p) :
      HomotopyGroup (Fin n) B ((ContinuousMap.snd.comp i) y))
    (Quotient.mk _ (loopMap (ContinuousMap.snd.comp i) q))
  obtain ⟨F⟩ := Quotient.exact e1
  obtain ⟨G⟩ := Quotient.exact e2
  have H : ContinuousMap.HomotopicRel _ _ (Cube.boundary (Fin n)) :=
    Nonempty.intro ((F.prod G).compContinuousMap r)
  have goal : ContinuousMap.HomotopicRel (p : C(Fin n → unitInterval, Y))
      (q : C(Fin n → unitInterval, Y)) (Cube.boundary (Fin n)) := by
    convert H using 1 <;>
      (ext t; first | exact (hri _).symm | simp [loopMap, hri])
  exact goal

theorem main : Hypothesis → Result := by
  intro h X₁ X₂ _ _ _ _ C₁ C₂ _ _ hd₁ hd₂ hc₁ hc₂ ha₁ ha₂ E₁ E₂ he₁ he₂ Y _ i r hri
  exact retract_prod_aspherical (h X₁ C₁ hd₁ hc₁ ha₁ E₁ he₁) (h X₂ C₂ hd₂ hc₂ ha₂ E₂ he₂)
    i r hri

theorem reverse : Result → Hypothesis := by
  intro h X _ _ C _ hd hc ha E he
  exact h X X C C hd hd hc hc ha ha E E he he E.carrier
    ⟨fun y => (y, y), by fun_prop⟩ ContinuousMap.fst (fun _ => rfl)
