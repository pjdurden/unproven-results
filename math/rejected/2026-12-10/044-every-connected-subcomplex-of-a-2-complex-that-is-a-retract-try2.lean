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

/-- Every connected subcomplex of a CW complex of dimension at most 2 that is a retract
of a real normed space is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    (∃ r : C(X, X), (∀ x, r x ∈ C) ∧ ∀ x ∈ C, r x = x) →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

theorem retract_aspherical {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (r : C(X, X)) (hr : ∀ x, r x ∈ C) (hfix : ∀ x ∈ C, r x = x) :
    IsAsphericalSpace C := by
  intro n _ y
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun p q => ?_
  have hp : ∀ s ∈ Cube.boundary (Fin n), ((p.1 s : C) : X) = (y : X) := fun s hs =>
    congrArg Subtype.val (GenLoop.boundary p s hs)
  have hq : ∀ s ∈ Cube.boundary (Fin n), ((q.1 s : C) : X) = (y : X) := fun s hs =>
    congrArg Subtype.val (GenLoop.boundary q s hs)
  refine Quotient.sound (Nonempty.intro
    (⟨⟨⟨fun z => ⟨r ((1 - (z.1 : ℝ)) • ((p.1 z.2 : C) : X) + (z.1 : ℝ) • ((q.1 z.2 : C) : X)),
        hr _⟩, ?_⟩, ?_, ?_⟩, ?_⟩ :
      ContinuousMap.HomotopyRel p.1 q.1 (Cube.boundary (Fin n))))
  · exact Continuous.subtype_mk (r.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (p.1.continuous.comp continuous_snd))).add
       ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (q.1.continuous.comp continuous_snd))))) _
  · intro x
    apply Subtype.ext
    show r ((1 - ((0 : unitInterval) : ℝ)) • ((p.1 x : C) : X)
      + ((0 : unitInterval) : ℝ) • ((q.1 x : C) : X)) = ((p.1 x : C) : X)
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero]
    exact hfix _ (p.1 x).2
  · intro x
    apply Subtype.ext
    show r ((1 - ((1 : unitInterval) : ℝ)) • ((p.1 x : C) : X)
      + ((1 : unitInterval) : ℝ) • ((q.1 x : C) : X)) = ((q.1 x : C) : X)
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_smul, zero_add, one_smul]
    exact hfix _ (q.1 x).2
  · intro t x hx
    apply Subtype.ext
    show r ((1 - (t : ℝ)) • ((p.1 x : C) : X) + (t : ℝ) • ((q.1 x : C) : X))
      = ((p.1 x : C) : X)
    rw [hp x hx, hq x hx, ← add_smul, sub_add_cancel, one_smul]
    exact hfix _ y.2

theorem main : Hypothesis → Result := by
  intro h X i1 i2 C i3 hdim hret E hE
  obtain ⟨r, hr, hfix⟩ := hret
  have hrange : Set.range r = C := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact hr z
    · intro hx
      exact ⟨x, hfix x hx⟩
  have hconn : IsConnected C := by
    have h1 : IsConnected (Set.univ : Set X) :=
      ((convex_univ : Convex ℝ (Set.univ : Set X)).isPathConnected Set.univ_nonempty).isConnected
    rw [← hrange, ← Set.image_univ]
    exact h1.image r r.continuous.continuousOn
  exact h X C hdim hconn (retract_aspherical C r hr hfix) E hE
