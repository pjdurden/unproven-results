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

/-- Every connected subcomplex of a nonempty convex set in a real normed space,
carrying a CW structure of dimension at most 2, is aspherical. -/
def Result : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (C : Set V) [CWComplex C],
    Convex ℝ C →
    C.Nonempty →
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

/-- The straight-line homotopy rel boundary between two based cubes in a convex set. -/
def lineHomotopy {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    (hC : Convex ℝ C) {n : ℕ} {y : ↥C} (p q : GenLoop (Fin n) (↥C) y) :
    ContinuousMap.HomotopyRel p.1 q.1 (Cube.boundary (Fin n)) where
  toFun z := ⟨(1 - (z.1 : ℝ)) • ((p.1 z.2 : ↥C) : V) + (z.1 : ℝ) • ((q.1 z.2 : ↥C) : V),
    hC (p.1 z.2).2 (q.1 z.2).2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel 1 (z.1 : ℝ))⟩
  continuous_toFun := by
    have h0 : Continuous fun z : unitInterval × (Fin n → unitInterval) => ((z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous fun z : unitInterval × (Fin n → unitInterval) =>
        ((p.1 z.2 : ↥C) : V) :=
      continuous_subtype_val.comp (p.1.continuous.comp continuous_snd)
    have h2 : Continuous fun z : unitInterval × (Fin n → unitInterval) =>
        ((q.1 z.2 : ↥C) : V) :=
      continuous_subtype_val.comp (q.1.continuous.comp continuous_snd)
    exact Continuous.subtype_mk (((continuous_const.sub h0).smul h1).add (h0.smul h2)) _
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp
  prop' t x hx := by
    have hp := p.2 x hx
    have hp' : ((p.1 x : ↥C) : V) = (y : V) := congrArg Subtype.val (p.2 x hx)
    have hq' : ((q.1 x : ↥C) : V) = (y : V) := congrArg Subtype.val (q.2 x hx)
    apply Subtype.ext
    simp [hp]
    change (1 - (t : ℝ)) • ((p.1 x : ↥C) : V) + (t : ℝ) • ((q.1 x : ↥C) : V) = (y : V)
    rw [hp', hq', ← add_smul, sub_add_cancel, one_smul]

/-- Convex subsets of real normed spaces are aspherical. -/
theorem convex_aspherical {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    (hC : Convex ℝ C) : IsAsphericalSpace (↥C) := by
  intro n _ y
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  exact Quotient.sound (Nonempty.intro (lineHomotopy hC p q))

theorem main : Hypothesis → Result := by
  intro h V _ _ C _ hC hne hdim E hE
  exact h V C hdim (hC.isConnected hne) (convex_aspherical hC) E hE
