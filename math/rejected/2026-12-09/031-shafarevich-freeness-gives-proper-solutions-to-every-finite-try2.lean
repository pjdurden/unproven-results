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
/-- A homomorphism from `GalQAb` to a (discrete) group is continuous. -/
def IsContHom {A : Type} [Group A] (φ : GalQAb →* A) : Prop :=
  ∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})

/-- If some finite group receives infinitely many continuous homomorphisms from
`Gal(Q̄/Q^ab)`, then every finite embedding problem for `Gal(Q̄/Q^ab)` has a proper
(surjective) continuous solution. -/
def Result : Prop :=
  ∀ (K : Type) [Group K] [Finite K],
    Set.Infinite {χ : GalQAb →* K | IsContHom χ} →
    ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
      Function.Surjective α →
      ∀ φ : GalQAb →* A, IsContHom φ → Function.Surjective φ →
        ∃ ψ : GalQAb →* B, IsContHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ

-- @@ Proof
theorem infinite_of_free {G : Type} [Group G] [TopologicalSpace G] {X : Type} (ι : X → G)
    (huniv : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (K : Type) [Group K] [Finite K]
    (hK : Set.Infinite {χ : G →* K | ∀ k : K, IsOpen ((χ : G → K) ⁻¹' {k})}) :
    Infinite X := by
  rcases finite_or_infinite X with hX | hX
  · exfalso
    refine Set.not_infinite.mpr ?_ hK
    refine Set.Finite.of_finite_image (f := fun χ : G →* K => fun x => χ (ι x))
      (Set.toFinite _) ?_
    intro χ₁ h₁ χ₂ h₂ heq
    obtain ⟨φ, _, huniq⟩ := huniv K (fun x => χ₁ (ι x)) (Set.toFinite _)
    have e1 := huniq χ₁ ⟨h₁, fun x => rfl⟩
    have e2 := huniq χ₂ ⟨h₂, fun x => (congrFun heq x).symm⟩
    rw [e1, e2]
  · exact hX

theorem proper_solution {G : Type} [Group G] [TopologicalSpace G] {X : Type} (ι : X → G)
    (hconv : ∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U})
    (huniv : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    [Infinite X]
    (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A)
    (hα : Function.Surjective α) (φ : G →* A)
    (hφ : ∀ a : A, IsOpen ((φ : G → A) ⁻¹' {a})) (hφs : Function.Surjective φ) :
    ∃ ψ : G →* B, (∀ b : B, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧ Function.Surjective ψ ∧
      α.comp ψ = φ := by
  classical
  have hker : IsOpen ((φ.ker : Set G)) := by
    have e : ((φ.ker : Set G)) = (φ : G → A) ⁻¹' {1} := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [e]
    exact hφ 1
  obtain ⟨S, hSdef⟩ : ∃ S : Set X, S = {x | ι x ∉ φ.ker} := ⟨_, rfl⟩
  have hS : S.Finite := by
    rw [hSdef]
    exact hconv φ.ker hker
  have hmemS : ∀ x, x ∈ S ↔ φ (ι x) ≠ 1 := by
    intro x
    rw [hSdef]
    simp [MonoidHom.mem_ker]
  have hinf : (Sᶜ : Set X).Infinite := hS.infinite_compl
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (↥α.ker)
  let d : ↥α.ker → X := fun m => ((Set.Infinite.natEmbedding Sᶜ hinf) (eqv m : ℕ) : X)
  have hd_inj : Function.Injective d := by
    intro m₁ m₂ h
    apply eqv.injective
    apply Fin.ext
    exact (Set.Infinite.natEmbedding Sᶜ hinf).injective (Subtype.ext h)
  have hd_S : ∀ m, d m ∉ S := fun m => ((Set.Infinite.natEmbedding Sᶜ hinf) (eqv m : ℕ)).2
  have hd_ker : ∀ m, φ (ι (d m)) = 1 := by
    intro m
    by_contra hne
    exact hd_S m ((hmemS _).2 hne)
  let f : X → B := fun x =>
    if h : ∃ m : ↥α.ker, d m = x then (Classical.choose h).1
    else if φ (ι x) = 1 then 1 else Function.surjInv hα (φ (ι x))
  have hf_d : ∀ m : ↥α.ker, f (d m) = m.1 := by
    intro m
    have h : ∃ m' : ↥α.ker, d m' = d m := ⟨m, rfl⟩
    dsimp only [f]
    rw [dif_pos h]
    exact congrArg Subtype.val (hd_inj (Classical.choose_spec h))
  have hf_α : ∀ x, α (f x) = φ (ι x) := by
    intro x
    by_cases h : ∃ m : ↥α.ker, d m = x
    · obtain ⟨m, rfl⟩ := h
      rw [hf_d m, MonoidHom.mem_ker.mp m.2, hd_ker m]
    · dsimp only [f]
      rw [dif_neg h]
      split_ifs with h1
      · rw [map_one, h1]
      · exact Function.surjInv_eq hα _
  have hsupp : {x | f x ≠ 1}.Finite := by
    apply (hS.union (Set.finite_range d)).subset
    intro x hx
    have hx' : f x ≠ 1 := hx
    by_contra hc
    simp only [Set.mem_union, Set.mem_range, not_or] at hc
    obtain ⟨hcS, hcr⟩ := hc
    apply hx'
    dsimp only [f]
    rw [dif_neg hcr]
    have : φ (ι x) = 1 := by
      by_contra hne
      exact hcS ((hmemS x).2 hne)
    rw [if_pos this]
  obtain ⟨ψ, ⟨hψc, hψι⟩, -⟩ := huniv B f hsupp
  have hcomp_cont : ∀ a : A, IsOpen (((α.comp ψ : G →* A) : G → A) ⁻¹' {a}) := by
    intro a
    have e : ((α.comp ψ : G →* A) : G → A) ⁻¹' {a}
        = ⋃ b ∈ (α : B → A) ⁻¹' {a}, (ψ : G → B) ⁻¹' {b} := by
      rw [Set.biUnion_preimage_singleton]
      rfl
    rw [e]
    exact isOpen_biUnion (fun b _ => hψc b)
  obtain ⟨χ, -, huq⟩ := huniv A (fun x => φ (ι x))
    (hS.subset (fun x hx => (hmemS x).2 hx))
  have hc : α.comp ψ = φ := by
    refine (huq (α.comp ψ) ⟨hcomp_cont, fun x => ?_⟩).trans (huq φ ⟨hφ, fun x => rfl⟩).symm
    show α (ψ (ι x)) = φ (ι x)
    rw [hψι, hf_α]
  have hsurj : Function.Surjective ψ := by
    intro b
    obtain ⟨g, hg⟩ := hφs (α b)
    have hαψ : α (ψ g) = φ g := DFunLike.congr_fun hc g
    have hm : (ψ g)⁻¹ * b ∈ α.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hαψ, hg, inv_mul_cancel]
    refine ⟨g * ι (d ⟨(ψ g)⁻¹ * b, hm⟩), ?_⟩
    rw [map_mul, hψι, hf_d]
    show ψ g * ((ψ g)⁻¹ * b) = b
    exact mul_inv_cancel_left _ _
  exact ⟨ψ, hψc, hsurj, hc⟩

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis IsFreeProfinite at hyp
  unfold Result
  intro K _ _ hK A B _ _ _ _ α hα φ hφ hφs
  obtain ⟨_, _, _, X, ι, hconv, _, huniv⟩ := hyp
  haveI : Infinite X := infinite_of_free ι huniv K hK
  exact proper_solution ι hconv huniv A B α hα φ hφ hφs
