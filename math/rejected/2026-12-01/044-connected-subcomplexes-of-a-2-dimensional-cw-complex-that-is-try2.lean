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

/-- If a CW complex `C` of dimension at most 2 in a real Hausdorff topological vector
space is nonempty and is a retract of a convex set `K`, then every connected
subcomplex of `C` is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [T2Space X] (K C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    C.Nonempty →
    Convex ℝ K → ∀ hCK : C ⊆ K, ∀ r : C(K, C), (∀ x (hx : x ∈ C), r ⟨x, hCK hx⟩ = ⟨x, hx⟩) →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier

-- @@ Proof
open Topology Topology.RelCWComplex

/-- Straight-line contraction of a cube map toward a point, inside a convex set. -/
def contr {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {K S : Set X} (hK : Convex ℝ K)
    (hSK : S ⊆ K) {N : Type*} (p : C((N → unitInterval), S)) (y : S) :
    C(unitInterval × (N → unitInterval), K) where
  toFun x := ⟨(1 - (x.1 : ℝ)) • ((p x.2 : S) : X) + (x.1 : ℝ) • (y : X),
    hK (hSK (p x.2).2) (hSK y.2) (sub_nonneg.mpr x.1.2.2) x.1.2.1 (sub_add_cancel 1 _)⟩
  continuous_toFun := by
    have h1 : Continuous (fun x : unitInterval × (N → unitInterval) => (x.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun x : unitInterval × (N → unitInterval) => ((p x.2 : S) : X)) :=
      continuous_subtype_val.comp (p.continuous.comp continuous_snd)
    apply Continuous.subtype_mk
    exact ((continuous_const.sub h1).smul h2).add (h1.smul continuous_const)

lemma contr_apply {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {K S : Set X} (hK : Convex ℝ K)
    (hSK : S ⊆ K) {N : Type*} (p : C((N → unitInterval), S)) (y : S)
    (t : unitInterval) (u : N → unitInterval) :
    ((contr hK hSK p y (t, u) : K) : X) = (1 - (t : ℝ)) • ((p u : S) : X) + (t : ℝ) • (y : X) :=
  rfl

theorem aspherical_of_retract_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {K S : Set X}
    (hK : Convex ℝ K) (hSK : S ⊆ K) (r : C(K, S))
    (hr : ∀ x (hx : x ∈ S), r ⟨x, hSK hx⟩ = ⟨x, hx⟩) :
    IsAsphericalSpace S := by
  have hr' : ∀ z : K, ∀ hz : (z : X) ∈ S, r z = ⟨z, hz⟩ := by
    rintro ⟨z, hzK⟩ hz
    exact hr z hz
  intro n _ y
  have key : ∀ p : GenLoop (Fin n) S y,
      ContinuousMap.HomotopicRel p.1 (ContinuousMap.const _ y) (Cube.boundary (Fin n)) := by
    intro p
    have hp : ∀ u ∈ Cube.boundary (Fin n), p.1 u = y := p.2
    refine ⟨{ toContinuousMap := r.comp (contr hK hSK p.1 y),
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro u
      show r (contr hK hSK p.1 y (0, u)) = p.1 u
      have hm : ((contr hK hSK p.1 y (0, u) : K) : X) = ((p.1 u : S) : X) := by
        rw [contr_apply]; simp
      rw [hr' _ (by rw [hm]; exact (p.1 u).2)]
      exact Subtype.ext hm
    · intro u
      show r (contr hK hSK p.1 y (1, u)) = y
      have hm : ((contr hK hSK p.1 y (1, u) : K) : X) = (y : X) := by
        rw [contr_apply]; simp
      rw [hr' _ (by rw [hm]; exact y.2)]
      exact Subtype.ext hm
    · intro t u hu
      show r (contr hK hSK p.1 y (t, u)) = p.1 u
      have hm : ((contr hK hSK p.1 y (t, u) : K) : X) = ((p.1 u : S) : X) := by
        rw [contr_apply, hp u hu, ← add_smul, sub_add_cancel, one_smul]
      rw [hr' _ (by rw [hm]; exact (p.1 u).2)]
      exact Subtype.ext hm
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  apply Quotient.sound
  exact (key p).trans (key q).symm

theorem main : Hypothesis → Result := by
  intro hH X _ _ _ _ _ _ K C _ hdim hCne hK hCK r hr E hE
  obtain ⟨x0, hx0⟩ := hCne
  haveI : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (hK.isConnected ⟨x0, hCK hx0⟩)
  have hrange : Set.range (fun z : K => ((r z : C) : X)) = C := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (r z).2
    · intro hx
      refine ⟨⟨x, hCK hx⟩, ?_⟩
      show ((r ⟨x, hCK hx⟩ : C) : X) = x
      rw [hr x hx]
  have hC : IsConnected C := by
    rw [← hrange]
    exact isConnected_range (continuous_subtype_val.comp r.continuous)
  have hA : IsAsphericalSpace C := aspherical_of_retract_convex hK hCK r hr
  exact hH X C hdim hC hA E hE
