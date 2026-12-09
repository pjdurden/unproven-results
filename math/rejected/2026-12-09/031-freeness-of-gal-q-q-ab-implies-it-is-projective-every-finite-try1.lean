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
/-- Projectivity of `Gal(Q̄/Q^ab)`: every finite embedding problem
`α : B ↠ A`, `φ : G → A` continuous, has a continuous weak solution. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧ α.comp ψ = φ

-- @@ Proof
theorem proj_of_free {G : Type} [Group G] [TopologicalSpace G] (hG : IsFreeProfinite G)
    (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A)
    (hα : Function.Surjective α) (φ : G →* A)
    (hφ : ∀ a : A, IsOpen ((φ : G → A) ⁻¹' {a})) :
    ∃ ψ : G →* B, (∀ b : B, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧ α.comp ψ = φ := by
  classical
  obtain ⟨_, _, _, X, ι, hconv, _, huniv⟩ := hG
  have hsec : ∃ s : A → B, (∀ a, α (s a) = a) ∧ s 1 = 1 := by
    refine ⟨fun a => if a = 1 then 1 else Classical.choose (hα a), fun a => ?_, by simp⟩
    show α (if a = 1 then 1 else Classical.choose (hα a)) = a
    by_cases h : a = 1
    · subst h; simp
    · rw [if_neg h]; exact Classical.choose_spec (hα a)
  obtain ⟨s, hs, hs1⟩ := hsec
  have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    have : ((φ.ker : Subgroup G) : Set G) = (φ : G → A) ⁻¹' {1} := by
      ext g; simp [MonoidHom.mem_ker]
    rw [this]; exact hφ 1
  have hfin : Set.Finite {x | ι x ∉ φ.ker} := hconv φ.ker hker
  have hffin : Set.Finite {x | s (φ (ι x)) ≠ 1} := by
    apply hfin.subset
    intro x hx
    simp only [Set.mem_setOf_eq, MonoidHom.mem_ker] at hx ⊢
    intro h
    apply hx
    rw [h, hs1]
  obtain ⟨ψ, ⟨hψc, hψι⟩, _⟩ := huniv B (fun x => s (φ (ι x))) hffin
  refine ⟨ψ, hψc, ?_⟩
  have hgfin : Set.Finite {x | (fun x => φ (ι x)) x ≠ 1} := by
    apply hfin.subset
    intro x hx
    simp only [Set.mem_setOf_eq, MonoidHom.mem_ker] at hx ⊢
    exact hx
  obtain ⟨χ, _, hχuniq⟩ := huniv A (fun x => φ (ι x)) hgfin
  have hcomp : ∀ a : A, IsOpen (((α.comp ψ : G →* A) : G → A) ⁻¹' {a}) := by
    intro a
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(ψ : G → B) ⁻¹' {ψ g}, ?_, hψc (ψ g), by simp⟩
    intro g' hg'
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg hg' ⊢
    show α (ψ g') = a
    rw [hg']
    exact hg
  have h1 : α.comp ψ = χ := by
    apply hχuniq
    refine ⟨hcomp, fun x => ?_⟩
    show α (ψ (ι x)) = φ (ι x)
    rw [hψι x]
    exact hs _
  have h2 : φ = χ := hχuniq _ ⟨hφ, fun x => rfl⟩
  rw [h1, h2]

theorem main : Hypothesis → Result := by
  intro h A B _ _ _ _ α hα φ hφ
  exact proj_of_free (G := GalQAb) h A B α hα φ hφ
