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
solvable: continuous maps to `A` lift through any surjection `B → A` of finite groups. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧ α.comp ψ = φ

-- @@ Proof
theorem free_projective {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsFreeProfinite G) :
    ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
      Function.Surjective α →
      ∀ φ : G →* A, (∀ a : A, IsOpen ((φ : G → A) ⁻¹' {a})) →
        ∃ ψ : G →* B, (∀ b : B, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧ α.comp ψ = φ := by
  classical
  obtain ⟨_, _, _, X, ι, hopen, _, hfree⟩ := hG
  intro A B _ _ _ _ α hα φ hφ
  have hKset : ((φ.ker : Subgroup G) : Set G) = (φ : G → A) ⁻¹' {1} := by
    ext g
    simp [MonoidHom.mem_ker]
  have hK : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    rw [hKset]; exact hφ 1
  have hfinK : Set.Finite {x | ι x ∉ φ.ker} := hopen _ hK
  obtain ⟨s, hs, hs1⟩ : ∃ s : A → B, (∀ a, α (s a) = a) ∧ s 1 = 1 :=
    ⟨fun a => if a = 1 then 1 else Function.surjInv hα a,
      fun a => by
        by_cases h : a = 1
        · simp [h]
        · simp [h, Function.surjInv_eq hα],
      by simp⟩
  have hf : Set.Finite {x | s (φ (ι x)) ≠ 1} := by
    apply hfinK.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro hmem
    apply hx
    rw [(MonoidHom.mem_ker).1 hmem, hs1]
  have hf' : Set.Finite {x | φ (ι x) ≠ 1} := by
    apply hfinK.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro hmem
    exact hx ((MonoidHom.mem_ker).1 hmem)
  obtain ⟨ψ, ⟨hψc, hψι⟩, _⟩ := hfree B (fun x => s (φ (ι x))) hf
  obtain ⟨χ, _, huniq⟩ := hfree A (fun x => φ (ι x)) hf'
  have hcont : ∀ a : A, IsOpen (((α.comp ψ : G →* A) : G → A) ⁻¹' {a}) := by
    intro a
    have : ((α.comp ψ : G →* A) : G → A) ⁻¹' {a}
        = ⋃ b ∈ {b : B | α b = a}, (ψ : G → B) ⁻¹' {b} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Set.mem_setOf_eq, MonoidHom.coe_comp, Function.comp_apply, exists_prop]
      constructor
      · intro h; exact ⟨ψ g, h, rfl⟩
      · rintro ⟨b, hb, rfl⟩; exact hb
    rw [this]
    exact isOpen_biUnion (fun b _ => hψc b)
  have h1 : α.comp ψ = χ := huniq _ ⟨hcont, fun x => by
    show α (ψ (ι x)) = φ (ι x)
    rw [hψι x]
    exact hs _⟩
  have h2 : φ = χ := huniq _ ⟨hφ, fun x => rfl⟩
  exact ⟨ψ, hψc, h1.trans h2.symm⟩

theorem main : Hypothesis → Result := by
  intro h
  exact free_projective h
