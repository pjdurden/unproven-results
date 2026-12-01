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
/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` is weakly
solvable: continuous homomorphisms to a finite group lift along any surjection of
finite groups. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧
        α.comp ψ = φ

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro A B instA instB fA fB α hα φ hφ
  unfold Hypothesis IsFreeProfinite at hyp
  obtain ⟨_, _, _, X, ι, hopen, _, huniv⟩ := hyp
  have hker : IsOpen ((φ.ker : Subgroup GalQAb) : Set GalQAb) := by
    have hset : ((φ.ker : Subgroup GalQAb) : Set GalQAb) = (φ : GalQAb → A) ⁻¹' {1} := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [hset]
    exact hφ 1
  have hfin : Set.Finite {x | ι x ∉ φ.ker} := hopen φ.ker hker
  classical
  let f : X → B := fun x =>
    if φ (ι x) = 1 then (1 : B) else Function.surjInv hα (φ (ι x))
  have hfsupp : Set.Finite {x | f x ≠ 1} := by
    apply hfin.subset
    intro x hx
    have hx' : f x ≠ 1 := hx
    show ι x ∉ φ.ker
    rw [MonoidHom.mem_ker]
    intro h
    apply hx'
    show (if φ (ι x) = 1 then (1 : B) else Function.surjInv hα (φ (ι x))) = 1
    rw [if_pos h]
  have hαf : ∀ x, α (f x) = φ (ι x) := by
    intro x
    by_cases h : φ (ι x) = 1
    · show α (if φ (ι x) = 1 then (1 : B) else Function.surjInv hα (φ (ι x))) = φ (ι x)
      rw [if_pos h, h, map_one]
    · show α (if φ (ι x) = 1 then (1 : B) else Function.surjInv hα (φ (ι x))) = φ (ι x)
      rw [if_neg h]
      exact Function.surjInv_eq hα _
  obtain ⟨ψ, ⟨hψc, hψι⟩, -⟩ := huniv B f hfsupp
  refine ⟨ψ, hψc, ?_⟩
  have hsupp2 : Set.Finite {x | φ (ι x) ≠ 1} := by
    apply hfin.subset
    intro x hx
    simpa [MonoidHom.mem_ker] using hx
  obtain ⟨χ, _, hχuniq⟩ := huniv A (fun x => φ (ι x)) hsupp2
  have hc : ∀ a : A, IsOpen (((α.comp ψ : GalQAb →* A) : GalQAb → A) ⁻¹' {a}) := by
    intro a
    have hset : ((α.comp ψ : GalQAb →* A) : GalQAb → A) ⁻¹' {a} =
        ⋃ b ∈ {b : B | α b = a}, (ψ : GalQAb → B) ⁻¹' {b} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Set.mem_setOf_eq, MonoidHom.coe_comp, Function.comp_apply]
      constructor
      · intro h
        exact ⟨ψ g, h, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact hb
    rw [hset]
    exact isOpen_biUnion (fun b _ => hψc b)
  have h1 : α.comp ψ = χ := by
    apply hχuniq
    refine ⟨hc, ?_⟩
    intro x
    show α (ψ (ι x)) = φ (ι x)
    rw [hψι, hαf]
  have h2 : φ = χ := hχuniq _ ⟨hφ, fun x => rfl⟩
  exact h1.trans h2.symm
