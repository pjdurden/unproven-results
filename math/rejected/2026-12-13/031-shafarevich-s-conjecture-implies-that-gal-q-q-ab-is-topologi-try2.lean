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
/-- A topological group is topologically finitely generated. -/
def IsTopFinGen (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Set G, S.Finite ∧ closure ((Subgroup.closure S : Subgroup G) : Set G) = Set.univ

/-- Every finite embedding problem for `G` has a proper (surjective, continuous) solution. -/
def EmbeddingProblemsSolvable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (A B : Type) [Group A] [Finite A] [Group B] [Finite B] (φ : G →* A) (α : B →* A),
    (∀ a : A, IsOpen ((φ : G → A) ⁻¹' {a})) → Function.Surjective φ →
      Function.Surjective α →
      ∃ ψ : G →* B, (∀ b : B, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧
        Function.Surjective ψ ∧ α.comp ψ = φ

/-- `Gal(ℚ̄/ℚ^ab)` is topologically finitely generated, or it properly solves every finite
embedding problem. -/
def Result : Prop :=
  IsTopFinGen GalQAb ∨ EmbeddingProblemsSolvable GalQAb

-- @@ Proof
theorem free_dichotomy {G : Type} [Group G] [TopologicalSpace G]
    (h : IsFreeProfinite G) : IsTopFinGen G ∨ EmbeddingProblemsSolvable G := by
  classical
  obtain ⟨_, _, _, X, ι, hconv, hgen, huniv⟩ := h
  by_cases hX : Finite X
  · left
    exact ⟨Set.range ι, Set.finite_range ι, hgen⟩
  · right
    rw [not_finite_iff_infinite] at hX
    intro A B _ _ _ _ φ α hφc hφs hαs
    have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
      have : ((φ.ker : Subgroup G) : Set G) = (φ : G → A) ⁻¹' {1} := by
        ext g; simp [MonoidHom.mem_ker]
      rw [this]; exact hφc 1
    have hS0 : Set.Finite {x | φ (ι x) ≠ 1} := by
      have := hconv _ hker
      simpa [MonoidHom.mem_ker] using this
    obtain ⟨S, hSdef⟩ : ∃ S : Set X, S = {x | φ (ι x) ≠ 1} := ⟨_, rfl⟩
    have hmemS : ∀ x, x ∈ S ↔ φ (ι x) ≠ 1 := fun x => by subst hSdef; exact Iff.rfl
    have hS : S.Finite := by rw [hSdef]; exact hS0
    haveI : Infinite (↥Sᶜ) := (hS.infinite_compl).to_subtype
    obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin α.ker
    let E : α.ker ↪ ↥Sᶜ :=
      (eqv.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding (↥Sᶜ))
    let e : α.ker → X := fun k => ((E k : ↥Sᶜ) : X)
    have he_inj : Function.Injective e := fun a b hab =>
      E.injective (Subtype.val_injective hab)
    have heS : ∀ k, e k ∉ S := fun k => (E k).2
    choose sec hsec using hαs
    let f : X → B := fun x =>
      if x ∈ S then sec (φ (ι x)) else if h : ∃ k, e k = x then (h.choose : B) else 1
    have hf_fin : Set.Finite {x | f x ≠ 1} := by
      apply (hS.union (Set.finite_range e)).subset
      intro x hx
      by_contra hc
      have h1 : x ∉ S := fun h => hc (Or.inl h)
      have h2 : ¬ ∃ k, e k = x := fun h => hc (Or.inr h)
      apply hx
      show (if x ∈ S then sec (φ (ι x))
        else if h : ∃ k, e k = x then (h.choose : B) else 1) = 1
      rw [if_neg h1, dif_neg h2]
    obtain ⟨ψ, ⟨hψc, hψι⟩, -⟩ := huniv B f hf_fin
    have hfe : ∀ k, f (e k) = k := by
      intro k
      have h1 : ∃ k', e k' = e k := ⟨k, rfl⟩
      show (if e k ∈ S then sec (φ (ι (e k)))
        else if h : ∃ k', e k' = e k then (h.choose : B) else 1) = k
      rw [if_neg (heS k), dif_pos h1]
      exact congrArg Subtype.val (he_inj h1.choose_spec)
    have hpre : ∀ T : Set B, IsOpen ((ψ : G → B) ⁻¹' T) := fun T => by
      rw [← Set.biUnion_preimage_singleton]
      exact isOpen_biUnion (fun b _ => hψc b)
    have hcomp : α.comp ψ = φ := by
      obtain ⟨φ0, _, huniq⟩ := huniv A (fun x => φ (ι x)) hS0
      have h1 : α.comp ψ = φ0 := by
        apply huniq
        refine ⟨fun a => ?_, fun x => ?_⟩
        · rw [MonoidHom.coe_comp, Set.preimage_comp]
          exact hpre _
        · rw [MonoidHom.comp_apply, hψι x]
          by_cases hx : x ∈ S
          · show α (if x ∈ S then sec (φ (ι x))
              else if h : ∃ k, e k = x then (h.choose : B) else 1) = φ (ι x)
            rw [if_pos hx, hsec]
          · have h1 : φ (ι x) = 1 := by
              have := (not_congr (hmemS x)).mp hx
              exact not_not.mp this
            rw [h1]
            show α (if x ∈ S then sec (φ (ι x))
              else if h : ∃ k, e k = x then (h.choose : B) else 1) = 1
            rw [if_neg hx]
            split_ifs with h2
            · exact MonoidHom.mem_ker.mp h2.choose.2
            · exact map_one α
      have h2 : φ = φ0 := huniq φ ⟨hφc, fun x => rfl⟩
      rw [h1, h2]
    refine ⟨ψ, hψc, ?_, hcomp⟩
    intro b
    obtain ⟨g, hg⟩ := hφs (α b)
    have hαψ : α (ψ g) = φ g :=
      (MonoidHom.comp_apply α ψ g).symm.trans (DFunLike.congr_fun hcomp g)
    have hk : (ψ g)⁻¹ * b ∈ α.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hαψ, hg, inv_mul_cancel]
    refine ⟨g * ι (e ⟨_, hk⟩), ?_⟩
    rw [map_mul, hψι, hfe]
    exact mul_inv_cancel_left (ψ g) b

theorem main : Hypothesis → Result := fun h => free_dichotomy h
