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
/-- A homomorphism from a topological group to a finite group is continuous, for the
discrete topology on the target, exactly when all its fibres are open. -/
def ContHom {G H : Type} [Group G] [TopologicalSpace G] [Group H] (φ : G →* H) : Prop :=
  ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})

/-- If `Gal(Q̄/ℚ^ab)` has infinitely many continuous characters of order two (a classical
fact), then every finite embedding problem for it is properly solvable: every continuous
surjection onto `A` lifts to a continuous surjection onto `B` through any `B ↠ A`. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) | ContHom χ} →
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, ContHom φ → Function.Surjective φ →
      ∃ ψ : GalQAb →* B, ContHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ

-- @@ Proof
theorem contHom_comp {G B A : Type} [Group G] [TopologicalSpace G] [Group B] [Group A]
    (ψ : G →* B) (hψ : ContHom ψ) (α : B →* A) : ContHom (α.comp ψ) := by
  intro a
  have h : ((α.comp ψ : G →* A) : G → A) ⁻¹' {a} =
      ⋃ b ∈ {b : B | α b = a}, (ψ : G → B) ⁻¹' {b} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_setOf_eq,
      MonoidHom.coe_comp, Function.comp_apply, exists_prop]
    constructor
    · intro hg
      exact ⟨ψ g, hg, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact hb
  rw [h]
  exact isOpen_biUnion (fun b _ => hψ b)

theorem finite_contHom_of_finite {G : Type} [Group G] [TopologicalSpace G]
    (X : Type) [Finite X] (ι : X → G)
    (huniv : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (H : Type) [Group H] [Finite H] :
    Set.Finite {χ : G →* H | ContHom χ} := by
  apply Set.Finite.of_finite_image (f := fun χ : G →* H => fun x => χ (ι x)) (Set.toFinite _)
  intro χ₁ h₁ χ₂ h₂ heq
  exact (huniv H (fun x => χ₁ (ι x)) (Set.toFinite _)).unique ⟨h₁, fun x => rfl⟩
    ⟨h₂, fun x => (congrFun heq x).symm⟩

theorem proper_lift {G : Type} [Group G] [TopologicalSpace G]
    (X : Type) [Infinite X] (ι : X → G)
    (hconv : ∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U})
    (huniv : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A)
    (hα : Function.Surjective α) (φ : G →* A) (hφ : ContHom φ)
    (hφs : Function.Surjective φ) :
    ∃ ψ : G →* B, ContHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ := by
  classical
  have hker : ((φ.ker : Subgroup G) : Set G) = (φ : G → A) ⁻¹' {1} := by
    ext g
    simp [MonoidHom.mem_ker]
  have hS : Set.Finite {x : X | φ (ι x) ≠ 1} := by
    refine (hconv φ.ker ?_).subset ?_
    · rw [hker]
      exact hφ 1
    · intro x hx
      simp only [Set.mem_setOf_eq, MonoidHom.mem_ker] at hx ⊢
      exact hx
  haveI : Infinite ↥({x : X | φ (ι x) ≠ 1}ᶜ) := hS.infinite_compl.to_subtype
  obtain ⟨n, ⟨eK⟩⟩ := Finite.exists_equiv_fin ↥α.ker
  let emb : ℕ ↪ ↥({x : X | φ (ι x) ≠ 1}ᶜ) := Infinite.natEmbedding _
  let e : α.ker → X := fun k => (emb ((eK k : Fin n) : ℕ) : X)
  have he_inj : Function.Injective e := by
    intro k₁ k₂ h
    apply eK.injective
    apply Fin.val_injective
    apply emb.injective
    exact Subtype.val_injective h
  have he_one : ∀ k, φ (ι (e k)) = 1 := by
    intro k
    have h0 := (emb ((eK k : Fin n) : ℕ)).2
    have h1 : ¬ (φ (ι (emb ((eK k : Fin n) : ℕ) : X)) ≠ 1) := h0
    exact not_not.mp h1
  obtain ⟨f, hf1, hf2, hf3⟩ : ∃ f : X → B, (∀ x, α (f x) = φ (ι x)) ∧
      (∀ k : α.ker, f (e k) = k) ∧
      {x | f x ≠ 1} ⊆ {x | φ (ι x) ≠ 1} ∪ Set.range e := by
    refine ⟨fun x => if h : ∃ k : α.ker, e k = x then ((Classical.choose h : α.ker) : B)
      else if φ (ι x) = 1 then 1 else Function.surjInv hα (φ (ι x)), ?_, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with h1 h2
      · have h3 := he_one (Classical.choose h1)
        rw [Classical.choose_spec h1] at h3
        rw [h3]
        exact MonoidHom.mem_ker.mp (Classical.choose h1).2
      · rw [h2, map_one]
      · exact Function.surjInv_eq hα _
    · intro k
      dsimp only
      have h : ∃ k' : α.ker, e k' = e k := ⟨k, rfl⟩
      rw [dif_pos h]
      exact congrArg Subtype.val (he_inj (Classical.choose_spec h))
    · intro x hx
      simp only [Set.mem_setOf_eq] at hx
      by_contra hc
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_range, not_or, ne_eq,
        not_not] at hc
      obtain ⟨hc1, hc2⟩ := hc
      apply hx
      rw [dif_neg hc2, if_pos hc1]
  have hfin : Set.Finite {x | f x ≠ 1} := (hS.union (Set.finite_range e)).subset hf3
  obtain ⟨ψ, ⟨hψc, hψι⟩, -⟩ := huniv B f hfin
  have hcomp : α.comp ψ = φ := by
    have hu := huniv A (fun x => φ (ι x)) hS
    exact hu.unique ⟨contHom_comp ψ hψc α, fun x => by simp [hψι, hf1]⟩
      ⟨hφ, fun x => rfl⟩
  refine ⟨ψ, hψc, ?_, hcomp⟩
  intro b
  obtain ⟨g, hg⟩ := hφs (α b)
  have hαg : α (ψ g) = α b := by
    have := DFunLike.congr_fun hcomp g
    simp only [MonoidHom.comp_apply] at this
    rw [this, hg]
  have hk : (ψ g)⁻¹ * b ∈ α.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hαg]
    simp
  refine ⟨g * ι (e ⟨_, hk⟩), ?_⟩
  rw [map_mul, hψι, hf2]
  simp

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis IsFreeProfinite at hyp
  obtain ⟨-, -, -, X, ι, hconv, -, huniv⟩ := hyp
  unfold Result
  intro hinf A B _ _ _ _ α hα φ hφ hφs
  have : Infinite X := by
    by_contra hX
    have : Finite X := not_infinite_iff_finite.mp hX
    have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
    exact Set.not_infinite.mpr (finite_contHom_of_finite X ι huniv _) hinf
  exact proper_lift X ι hconv huniv A B α hα φ hφ hφs
