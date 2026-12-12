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
solvable: continuous maps to a finite quotient lift continuously through any surjection. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B),
    Function.Surjective π →
    ∀ φ : GalQAb →* B, (∀ b : B, IsOpen ((φ : GalQAb → B) ⁻¹' {b})) →
      ∃ ψ : GalQAb →* A, (∀ a : A, IsOpen ((ψ : GalQAb → A) ⁻¹' {a})) ∧ π.comp ψ = φ

-- @@ Proof
theorem lift_of_free {G : Type} [Group G] [TopologicalSpace G] (hG : IsFreeProfinite G)
    (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B)
    (hπ : Function.Surjective π)
    (φ : G →* B) (hφ : ∀ b : B, IsOpen ((φ : G → B) ⁻¹' {b})) :
    ∃ ψ : G →* A, (∀ a : A, IsOpen ((ψ : G → A) ⁻¹' {a})) ∧ π.comp ψ = φ := by
  classical
  unfold IsFreeProfinite at hG
  obtain ⟨_, _, _, X, ι, hfin, _, hU⟩ := hG
  let s : B → A := fun b => if b = 1 then 1 else Function.surjInv hπ b
  have hs1 : s 1 = 1 := by
    show (if (1 : B) = 1 then (1 : A) else Function.surjInv hπ 1) = 1
    exact if_pos rfl
  have hs : ∀ b, π (s b) = b := by
    intro b
    by_cases h : b = 1
    · show π (if b = 1 then (1 : A) else Function.surjInv hπ b) = b
      rw [if_pos h, map_one, h]
    · show π (if b = 1 then (1 : A) else Function.surjInv hπ b) = b
      rw [if_neg h]
      exact Function.surjInv_eq hπ b
  have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    have : ((φ.ker : Subgroup G) : Set G) = (φ : G → B) ⁻¹' {1} := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [this]
    exact hφ 1
  have hf : Set.Finite {x | s (φ (ι x)) ≠ 1} := by
    apply (hfin φ.ker hker).subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro hmem
    rw [MonoidHom.mem_ker] at hmem
    apply hx
    rw [hmem]
    exact hs1
  obtain ⟨ψ, ⟨hψc, hψι⟩, _⟩ := hU A (fun x => s (φ (ι x))) hf
  refine ⟨ψ, hψc, ?_⟩
  have hfB : Set.Finite {x | φ (ι x) ≠ 1} := by
    apply (hfin φ.ker hker).subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro hmem
    exact hx (MonoidHom.mem_ker.mp hmem)
  obtain ⟨χ, _, huniq⟩ := hU B (fun x => φ (ι x)) hfB
  have hcont : ∀ b : B, IsOpen (((π.comp ψ) : G → B) ⁻¹' {b}) := by
    intro b
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(ψ : G → A) ⁻¹' {ψ g}, ?_, hψc _, rfl⟩
    intro g' hg'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, MonoidHom.coe_comp,
      Function.comp_apply] at hg hg' ⊢
    rw [hg']
    exact hg
  have h1 := huniq (π.comp ψ) ⟨hcont, fun x => by
    simp only [MonoidHom.comp_apply]
    rw [hψι x, hs]⟩
  have h2 := huniq φ ⟨hφ, fun x => rfl⟩
  exact h1.trans h2.symm

theorem main : Hypothesis → Result := by
  intro h A B _ _ _ _ π hπ φ hφ
  exact lift_of_free h A B π hπ φ hφ
