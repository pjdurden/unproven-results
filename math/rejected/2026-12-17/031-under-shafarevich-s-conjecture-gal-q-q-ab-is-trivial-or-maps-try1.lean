-- @@ Hyp
/-- The maximal abelian extension of `ℚ` inside a fixed algebraic closure: the
supremum of all Galois subextensions whose Galois group is commutative. -/
def QAb : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  ⨆ K : {K : IntermediateField ℚ (AlgebraicClosure ℚ) //
          IsGalois ℚ K ∧ ∀ σ τ : (K ≃ₐ[ℚ] K), σ * τ = τ * σ}, K.1

/-- The absolute Galois group of `ℚ^ab`, with its Krull topology. -/
abbrev GalQAb : Type := AlgebraicClosure ℚ ≃ₐ[QAb] AlgebraicClosure ℚ

/-- A topological group `G` is a free profinite group on a set `X` converging to `1`:
there is a map `ι : X → G` such that every open subgroup contains all but finitely many
`ι x`, the image topologically generates `G`, and for every finite group `H` and every map
`f : X → H` with `f x = 1` for almost all `x` there is exactly one continuous homomorphism
`G → H` (with `H` discrete) that extends `f`. -/
def IsFreeProfinite (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
  ∃ (X : Type) (ι : X → G),
    (∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U}) ∧
    closure ((Subgroup.closure (Set.range ι) : Subgroup G) : Set G) = Set.univ ∧
    ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x

/-- Shafarevich's conjecture: the absolute Galois group of `ℚ^ab` is a free profinite group. -/
def Hypothesis : Prop := IsFreeProfinite GalQAb

-- @@ Stmt
/-- Either the absolute Galois group of `ℚ^ab` is trivial, or it surjects continuously
(open fibres) onto every finite cyclic group `ℤ/(n+1)`. -/
def Result : Prop :=
  (∀ g : GalQAb, g = 1) ∨
  ∀ n : ℕ, ∃ φ : GalQAb →* Multiplicative (ZMod (n + 1)),
    (∀ h : Multiplicative (ZMod (n + 1)),
      IsOpen ((φ : GalQAb → Multiplicative (ZMod (n + 1))) ⁻¹' {h})) ∧
    Function.Surjective φ

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h
  obtain ⟨hC, hT2, hTD, X, ι, hfin, hgen, huniv⟩ := h
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · left
    intro g
    have hr : Set.range ι = ∅ := Set.range_eq_empty ι
    rw [hr, Subgroup.closure_empty, Subgroup.coe_bot, closure_singleton] at hgen
    have hg : g ∈ (Set.univ : Set GalQAb) := Set.mem_univ g
    rw [← hgen] at hg
    exact Set.mem_singleton_iff.mp hg
  · right
    have x0 : X := Classical.choice hX
    intro n
    let f : X → Multiplicative (ZMod (n + 1)) :=
      fun x => if x = x0 then Multiplicative.ofAdd 1 else 1
    have hf : Set.Finite {x | f x ≠ 1} := by
      apply (Set.finite_singleton x0).subset
      intro x hx
      rw [Set.mem_singleton_iff]
      by_contra hne
      exact hx (if_neg hne)
    obtain ⟨φ, ⟨hopen, hφ⟩, _⟩ := huniv (Multiplicative (ZMod (n + 1))) f hf
    refine ⟨φ, hopen, ?_⟩
    intro y
    refine ⟨ι x0 ^ (Multiplicative.toAdd y).val, ?_⟩
    have hx0 : f x0 = Multiplicative.ofAdd 1 := if_pos rfl
    rw [map_pow, hφ, hx0, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
