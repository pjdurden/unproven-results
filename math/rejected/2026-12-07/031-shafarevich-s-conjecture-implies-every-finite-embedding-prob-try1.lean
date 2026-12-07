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
solvable: continuous maps to a finite quotient `A` of `B` lift continuously through `B`. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite B] (α : B →* A), Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧ α.comp ψ = φ

-- @@ Proof
theorem free_projective {G : Type} [Group G] [TopologicalSpace G] (hG : IsFreeProfinite G)
    {A B : Type} [Group A] [Group B] [Finite B] (α : B →* A) (hα : Function.Surjective α)
    (φ : G →* A) (hφ : ∀ a : A, IsOpen ((φ : G → A) ⁻¹' {a})) :
    ∃ ψ : G →* B, (∀ b : B, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧ α.comp ψ = φ := by
  classical
  obtain ⟨_, _, _, X, ι, hopen, _, huniv⟩ := hG
  haveI : Finite A := Finite.of_surjective α hα
  have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    have : ((φ.ker : Subgroup G) : Set G) = (φ : G → A) ⁻¹' {1} := by
      ext g; simp [MonoidHom.mem_ker]
    rw [this]; exact hφ 1
  have hfin : Set.Finite {x | ι x ∉ φ.ker} := hopen _ hker
  obtain ⟨s, hs, hs1⟩ : ∃ s : A → B, (∀ a, α (s a) = a) ∧ s 1 = 1 :=
    ⟨fun a => if a = 1 then 1 else Function.surjInv hα a,
      fun a => by by_cases h : a = 1 <;> simp [h, Function.surjInv_eq], by simp⟩
  have hf : Set.Finite {x | s (φ (ι x)) ≠ 1} := by
    apply hfin.subset
    intro x hx
    simp only [Set.mem_setOf_eq, MonoidHom.mem_ker] at hx ⊢
    intro h
    exact hx (by rw [h, hs1])
  obtain ⟨ψ, ⟨hψo, hψι⟩, -⟩ := huniv B (fun x => s (φ (ι x))) hf
  refine ⟨ψ, hψo, ?_⟩
  have hψS : ∀ S : Set B, IsOpen ((ψ : G → B) ⁻¹' S) := by
    intro S
    have : (ψ : G → B) ⁻¹' S = ⋃ b ∈ S, (ψ : G → B) ⁻¹' {b} := by
      ext g; simp
    rw [this]; exact isOpen_biUnion (fun b _ => hψo b)
  have hg : Set.Finite {x | φ (ι x) ≠ 1} := by
    apply hfin.subset
    intro x hx
    simpa [MonoidHom.mem_ker] using hx
  have hcomp_open : ∀ a : A, IsOpen ((α.comp ψ : G → A) ⁻¹' {a}) := by
    intro a
    rw [MonoidHom.coe_comp, Set.preimage_comp]
    exact hψS _
  have hcomp_ι : ∀ x, (α.comp ψ) (ι x) = φ (ι x) := by
    intro x
    rw [MonoidHom.comp_apply, hψι x]
    exact hs _
  exact (huniv A (fun x => φ (ι x)) hg).unique ⟨hcomp_open, hcomp_ι⟩ ⟨hφ, fun x => rfl⟩

theorem main : Hypothesis → Result := by
  intro h A B _ _ _ α hα φ hφ
  exact free_projective h α hα φ hφ
