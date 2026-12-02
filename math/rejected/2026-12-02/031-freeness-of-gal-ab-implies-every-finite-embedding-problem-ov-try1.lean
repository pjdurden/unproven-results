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
/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` has a weak
solution: continuous homomorphisms to a finite group lift through any surjection. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : B →* A),
    Function.Surjective π →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧ π.comp ψ = φ

-- @@ Proof
lemma open_preimage_of_fibers {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    (ψ : G →* H) (h : ∀ b, IsOpen ((ψ : G → H) ⁻¹' {b})) (S : Set H) :
    IsOpen ((ψ : G → H) ⁻¹' S) := by
  have key : (ψ : G → H) ⁻¹' S = ⋃ b ∈ S, (ψ : G → H) ⁻¹' {b} := by
    first
      | exact (Set.biUnion_preimage_singleton _ _).symm
      | (ext g; simp)
  rw [key]
  exact isOpen_biUnion fun b _ => h b

theorem main : Hypothesis → Result := by
  intro hyp A B _ _ _ _ π hπ φ hφ
  classical
  obtain ⟨_, _, _, X, ι, hopen, _, huniv⟩ := hyp
  have hker : ((φ.ker : Subgroup GalQAb) : Set GalQAb) = (φ : GalQAb → A) ⁻¹' {1} := by
    ext g
    simp [MonoidHom.mem_ker]
  have hfinA : Set.Finite {x | φ (ι x) ≠ 1} := by
    have h1 := hopen φ.ker (by rw [hker]; exact hφ 1)
    simpa [MonoidHom.mem_ker] using h1
  obtain ⟨f, hfdef⟩ : ∃ f : X → B, ∀ x, f x =
      if φ (ι x) = 1 then (1 : B) else Classical.choose (hπ (φ (ι x))) :=
    ⟨_, fun x => rfl⟩
  have hf : ∀ x, π (f x) = φ (ι x) := by
    intro x
    rw [hfdef]
    split_ifs with h
    · rw [map_one, h]
    · exact Classical.choose_spec (hπ (φ (ι x)))
  have hfinB : Set.Finite {x | f x ≠ 1} := by
    apply hfinA.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro h
    apply hx
    rw [hfdef, if_pos h]
  obtain ⟨ψ, ⟨hψo, hψι⟩, _⟩ := huniv B f hfinB
  refine ⟨ψ, hψo, ?_⟩
  have hu := huniv A (fun x => φ (ι x)) hfinA
  refine hu.unique ⟨?_, ?_⟩ ⟨hφ, fun x => rfl⟩
  · intro a
    show IsOpen ((ψ : GalQAb → B) ⁻¹' ((π : B → A) ⁻¹' {a}))
    exact open_preimage_of_fibers ψ hψo _
  · intro x
    rw [MonoidHom.comp_apply, hψι x, hf x]
