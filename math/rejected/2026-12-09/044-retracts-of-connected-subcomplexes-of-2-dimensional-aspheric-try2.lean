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

/-- Any retract `Y` of a connected subcomplex of a connected aspherical CW complex of
dimension at most 2 is aspherical. Here `Y` is an arbitrary topological space and
`s : Y → E`, `r : E → Y` are continuous with `r ∘ s = id`. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ (Y : Type) [TopologicalSpace Y] (s : C(Y, E.carrier)) (r : C(E.carrier, Y)),
      (∀ y, r (s y) = y) → IsAsphericalSpace Y

-- @@ Proof
open Topology Topology.RelCWComplex

theorem comp_mem_genLoop {N Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y}
    (s : C(Y, Z)) (f : GenLoop N Y y) : s.comp f.1 ∈ GenLoop N Z (s y) := by
  show ∀ z ∈ Cube.boundary N, (s.comp f.1) z = s y
  intro z hz
  have hf : ∀ z ∈ Cube.boundary N, f.1 z = y := f.2
  exact congrArg s (hf z hz)

theorem retract_subsingleton {N Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (s : C(Y, Z)) (r : C(Z, Y)) (hrs : ∀ y, r (s y) = y) (y : Y)
    (hZ : Subsingleton (HomotopyGroup N Z (s y))) :
    Subsingleton (HomotopyGroup N Y y) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep b
  have key : (Quotient.mk _ (⟨s.comp f.1, comp_mem_genLoop s f⟩ : GenLoop N Z (s y)) :
      HomotopyGroup N Z (s y)) =
      Quotient.mk _ (⟨s.comp g.1, comp_mem_genLoop s g⟩ : GenLoop N Z (s y)) :=
    @Subsingleton.elim _ hZ _ _
  have h2 : ContinuousMap.HomotopicRel (s.comp f.1) (s.comp g.1) (Cube.boundary N) :=
    Quotient.exact key
  have H := (Classical.choice h2).compContinuousMap r
  have e : ∀ h : C(N → unitInterval, Y), r.comp (s.comp h) = h := by
    intro h
    ext t
    simp [hrs]
  rw [e, e] at H
  exact Quotient.sound (Nonempty.intro H : ContinuousMap.HomotopicRel f.1 g.1 (Cube.boundary N))

theorem main : Hypothesis → Result := by
  intro hH X _ _ C _ hdim hconn hasph E hE Y _ s r hrs n hn y
  exact retract_subsingleton s r hrs y (hH X C hdim hconn hasph E hE n hn (s y))

theorem reverse : Result → Hypothesis := by
  intro hR X _ _ C _ hdim hconn hasph E hE
  exact hR X C hdim hconn hasph E hE E.carrier (ContinuousMap.id _) (ContinuousMap.id _)
    (fun _ => rfl)
