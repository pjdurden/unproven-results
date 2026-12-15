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
/-- A homomorphism into a group regarded as discrete is continuous exactly when the
preimage of every point is open. -/
def IsLocallyConstantHom {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    (φ : G →* H) : Prop :=
  ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})

/-- Projectivity of the absolute Galois group of `ℚ^ab`: every finite embedding problem
over `ℚ^ab` admits a weak solution. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B),
    Function.Surjective π →
    ∀ φ : GalQAb →* B, IsLocallyConstantHom φ →
      ∃ ψ : GalQAb →* A, IsLocallyConstantHom ψ ∧ π.comp ψ = φ

-- @@ Proof
/-- Composing a locally constant homomorphism with any homomorphism of groups again gives a
locally constant homomorphism. -/
lemma isLocallyConstantHom_comp {G A B : Type} [Group G] [TopologicalSpace G]
    [Group A] [Group B] (ψ : G →* A) (hψ : IsLocallyConstantHom ψ) (π : A →* B) :
    IsLocallyConstantHom (π.comp ψ) := by
  intro b
  have hset : ((π.comp ψ : G →* B) : G → B) ⁻¹' {b}
      = ⋃ a : {a : A // π a = b}, (ψ : G → A) ⁻¹' {(a : A)} := by
    ext g
    constructor
    · intro hg
      simp only [Set.mem_preimage, Set.mem_singleton_iff, MonoidHom.coe_comp,
        Function.comp_apply] at hg
      exact Set.mem_iUnion.2 ⟨⟨ψ g, hg⟩, Set.mem_preimage.2 rfl⟩
    · intro hg
      obtain ⟨⟨a, ha⟩, hga⟩ := Set.mem_iUnion.1 hg
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hga
      simp only [Set.mem_preimage, Set.mem_singleton_iff, MonoidHom.coe_comp,
        Function.comp_apply]
      rw [hga]
      exact ha
  rw [hset]
  exact isOpen_iUnion fun a => hψ (a : A)

/-- A surjection of groups admits a set-theoretic section sending `1` to `1`. -/
lemma exists_normalized_section {A B : Type} [Group A] [Group B] (π : A →* B)
    (hπ : Function.Surjective π) : ∃ s : B → A, (∀ b, π (s b) = b) ∧ s 1 = 1 := by
  classical
  refine ⟨fun b => if b = 1 then 1 else Classical.choose (hπ b), fun b => ?_, by simp⟩
  by_cases hb : b = 1
  · simp [hb]
  · simp only [if_neg hb]
    exact Classical.choose_spec (hπ b)

theorem main : Hypothesis → Result := by
  intro hyp
  obtain ⟨-, -, -, X, ι, hfin, -, huniv⟩ := hyp
  intro A B _ _ _ _ π hπ φ hφ
  -- Step 2: `φ ∘ ι` is almost trivial, since the kernel of `φ` is open.
  have hkernel : ((MonoidHom.ker φ : Subgroup GalQAb) : Set GalQAb)
      = (φ : GalQAb → B) ⁻¹' {1} := MonoidHom.coe_ker φ
  have hfinf : Set.Finite {x | φ (ι x) ≠ 1} := by
    have hrw : {x | φ (ι x) ≠ 1} = {x | ι x ∉ MonoidHom.ker φ} := by
      ext x
      simp [MonoidHom.mem_ker]
    rw [hrw]
    refine hfin (MonoidHom.ker φ) ?_
    rw [hkernel]
    exact hφ 1
  -- Step 3: a normalized section of `π`.
  obtain ⟨s, hπs, hs1⟩ := exists_normalized_section π hπ
  -- Step 4: the lifted function on `X` is still almost trivial.
  have hg : Set.Finite {x | s (φ (ι x)) ≠ 1} := by
    refine hfinf.subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro hone
    exact hx (by rw [hone, hs1])
  -- Step 5: the universal property produces `ψ`.
  obtain ⟨ψ, ⟨hψcont, hψι⟩, -⟩ := huniv A (fun x => s (φ (ι x))) hg
  -- Step 7: uniqueness for `B` identifies `π ∘ ψ` with `φ`.
  obtain ⟨χ, -, huB⟩ := huniv B (fun x => φ (ι x)) hfinf
  have e1 : π.comp ψ = χ := by
    refine huB _ ⟨isLocallyConstantHom_comp ψ hψcont π, ?_⟩
    intro x
    show π (ψ (ι x)) = φ (ι x)
    rw [hψι x]
    exact hπs _
  have e2 : φ = χ := huB _ ⟨hφ, fun x => rfl⟩
  exact ⟨ψ, hψcont, by rw [e1, ← e2]⟩
