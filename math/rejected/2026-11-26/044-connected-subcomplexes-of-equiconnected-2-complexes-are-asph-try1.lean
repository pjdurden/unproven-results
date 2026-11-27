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

/-- An equiconnecting structure: a continuous choice of paths `μ (x, y, ·)` from `x` to `y`,
constant when `x = y`. Convex sets and CAT(0)-type geodesic spaces carry one. -/
def IsEquiconnected (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ μ : Y × Y × unitInterval → Y, Continuous μ ∧
    (∀ x y, μ (x, y, 0) = x) ∧ (∀ x y, μ (x, y, 1) = y) ∧ (∀ x t, μ (x, x, t) = x)

/-- Every connected subcomplex of a connected, equiconnected CW complex of dimension
at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsEquiconnected C →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem homotopicRel_of_combing {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (μ : Y × Y × unitInterval → Y) (hμ : Continuous μ)
    (h0 : ∀ x y, μ (x, y, 0) = x) (h1 : ∀ x y, μ (x, y, 1) = y)
    (hd : ∀ x t, μ (x, x, t) = x)
    (f g : C(Z, Y)) (S : Set Z) (hfg : ∀ z ∈ S, f z = g z) :
    f.HomotopicRel g S := by
  have hc : Continuous (fun p : unitInterval × Z => μ (f p.2, g p.2, p.1)) := by
    first
      | exact hμ.comp ((f.continuous.comp continuous_snd).prodMk
          ((g.continuous.comp continuous_snd).prodMk continuous_fst))
      | exact hμ.comp ((f.continuous.comp continuous_snd).prod_mk
          ((g.continuous.comp continuous_snd).prod_mk continuous_fst))
      | fun_prop
  let F : ContinuousMap.HomotopyRel f g S :=
    { toFun := fun p => μ (f p.2, g p.2, p.1)
      continuous_toFun := hc
      map_zero_left := fun z => h0 (f z) (g z)
      map_one_left := fun z => h1 (f z) (g z)
      prop' := by
        intro t z hz
        exact (congrArg (fun w => μ (f z, w, t)) (hfg z hz)).symm.trans (hd (f z) t) }
  exact Nonempty.intro F

theorem aspherical_of_equiconnected {Y : Type*} [TopologicalSpace Y]
    (h : IsEquiconnected Y) : IsAsphericalSpace Y := by
  obtain ⟨μ, hμ, h0, h1, hd⟩ := h
  intro n _ y
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := Quotient.exists_rep a
  obtain ⟨b', rfl⟩ := Quotient.exists_rep b
  apply Quotient.sound
  first
    | exact homotopicRel_of_combing μ hμ h0 h1 hd a'.1 b'.1 (Cube.boundary (Fin n))
        (fun z hz => (a'.2 z hz).trans (b'.2 z hz).symm)
    | (apply homotopicRel_of_combing μ hμ h0 h1 hd
       intro z hz
       exact (a'.2 z hz).trans (b'.2 z hz).symm)
    | (apply homotopicRel_of_combing μ hμ h0 h1 hd
       intro z hz
       exact (GenLoop.boundary a' z hz).trans (GenLoop.boundary b' z hz).symm)

theorem main : Hypothesis → Result := by
  intro hyp X _ _ C _ hdim hconn heq E hE
  exact hyp X C hdim hconn (aspherical_of_equiconnected heq) E hE
