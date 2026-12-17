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

/-- Push a based `n`-loop in a subset `A` forward along the inclusion into a larger subset `B`. -/
def pushLoop {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) {n : ℕ} {y : A}
    (p : GenLoop (Fin n) A y) : GenLoop (Fin n) B (⟨y.1, h y.2⟩ : B) :=
  ⟨⟨fun z => ⟨(p.1 z).1, h (p.1 z).2⟩,
      (continuous_subtype_val.comp p.1.continuous).subtype_mk (fun z => h (p.1 z).2)⟩,
    fun t ht => Subtype.ext (by
      show ((p.1 t : A) : X) = (y : X)
      first
        | exact congrArg Subtype.val (p.2 t ht)
        | simpa using congrArg Subtype.val (p.2 t ht))⟩

/-- In a connected aspherical CW complex of dimension at most 2, for nested subcomplexes
`E ⊆ F` with `E` connected, two based `n`-spheres (`n ≥ 2`) in `E` that become homotopic
in `F` were already homotopic in `E`: the inclusion is injective on `π_n`. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ (E F : Subcomplex C) (hEF : E.carrier ⊆ F.carrier), IsConnected E.carrier →
      ∀ (n : ℕ), 2 ≤ n → ∀ (y : E.carrier) (p q : GenLoop (Fin n) E.carrier y),
        GenLoop.Homotopic (pushLoop hEF p) (pushLoop hEF q) → GenLoop.Homotopic p q

-- @@ Proof
open Topology Topology.RelCWComplex

theorem homotopic_of_subsingleton {Y : Type*} [TopologicalSpace Y] {n : ℕ} {y : Y}
    (hs : Subsingleton (HomotopyGroup (Fin n) Y y)) (p q : GenLoop (Fin n) Y y) :
    GenLoop.Homotopic p q := by
  have h2 : Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y) p =
      Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y) q :=
    @Subsingleton.elim (HomotopyGroup (Fin n) Y y) hs _ _
  exact Quotient.exact h2

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hconn hasph E F hEF hE n hn y p q _
  exact homotopic_of_subsingleton (hyp X C hdim hconn hasph E hE n hn y) p q
