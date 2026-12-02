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
/-- A topological group is topologically finitely generated if some finite subset
generates a dense subgroup. -/
def TopFinGen (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Set G, S.Finite ∧ closure ((Subgroup.closure S : Subgroup G) : Set G) = Set.univ

/-- If the absolute Galois group of `ℚ^ab` is not topologically finitely generated, then every
finite embedding problem for it has a proper (surjective) solution. -/
def Result : Prop :=
  ¬ TopFinGen GalQAb →
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : B →* A),
    Function.Surjective π →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      Function.Surjective φ →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧
        Function.Surjective ψ ∧ π.comp ψ = φ

-- @@ Proof
lemma isOpen_preimage_of_fibers {G H : Type} [TopologicalSpace G] (f : G → H)
    (hf : ∀ h, IsOpen (f ⁻¹' {h})) (s : Set H) : IsOpen (f ⁻¹' s) := by
  have : f ⁻¹' s = ⋃ h ∈ s, f ⁻¹' {h} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [this]
  exact isOpen_biUnion fun h _ => hf h

theorem proper_of_free {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsFreeProfinite G) (hfg : ¬ TopFinGen G)
    (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : B →* A)
    (hπ : Function.Surjective π) (φ : G →* A)
    (hφc : ∀ a : A, IsOpen ((φ : G → A) ⁻¹' {a})) (hφs : Function.Surjective φ) :
    ∃ ψ : G →* B, (∀ b : B, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧
      Function.Surjective ψ ∧ π.comp ψ = φ := by
  classical
  obtain ⟨-, -, -, X, ι, hconv, hgen, huniv⟩ := hG
  -- Step 2: X is infinite
  have hXinf : Infinite X := by
    by_contra h
    have : Finite X := not_infinite_iff_finite.mp h
    exact hfg ⟨Set.range ι, Set.finite_range ι, hgen⟩
  -- Step 3: finitely many generators are moved by φ
  have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    have : ((φ.ker : Subgroup G) : Set G) = (φ : G → A) ⁻¹' {1} := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [this]
    exact hφc 1
  have hS : Set.Finite {x | φ (ι x) ≠ 1} :=
    (hconv φ.ker hker).subset (fun x hx => by simpa [MonoidHom.mem_ker] using hx)
  -- Step 4: spare generators indexed by ker π
  obtain ⟨e, he_inj, he_notS⟩ :
      ∃ e : π.ker → X, Function.Injective e ∧ ∀ k, φ (ι (e k)) = 1 := by
    have hSc : ({x | φ (ι x) ≠ 1} : Set X)ᶜ.Infinite := hS.infinite_compl
    obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (π.ker)
    let emb := Set.Infinite.natEmbedding _ hSc
    refine ⟨fun k => (emb (eqv k).val : X), ?_, ?_⟩
    · intro a b hab
      exact eqv.injective (Fin.val_injective (emb.injective (Subtype.val_injective hab)))
    · intro k
      by_contra hne
      exact (emb (eqv k).val).2 hne
  -- Step 5: the lift on generators
  obtain ⟨f, hfπ, hfin, hfk⟩ : ∃ f : X → B, (∀ x, π (f x) = φ (ι x)) ∧
      Set.Finite {x | f x ≠ 1} ∧ ∀ k : π.ker, f (e k) = k := by
    refine ⟨fun x => (if φ (ι x) = 1 then 1 else Function.surjInv hπ (φ (ι x))) *
        Function.extend e (fun k : π.ker => (k : B)) (fun _ => 1) x, ?_, ?_, ?_⟩
    · intro x
      dsimp only
      rw [map_mul]
      have h1 : π (if φ (ι x) = 1 then 1 else Function.surjInv hπ (φ (ι x))) = φ (ι x) := by
        split_ifs with h
        · rw [map_one, h]
        · exact Function.surjInv_eq hπ _
      have h2 : π (Function.extend e (fun k : π.ker => (k : B)) (fun _ => 1) x) = 1 := by
        by_cases hx : ∃ k, e k = x
        · obtain ⟨k, rfl⟩ := hx
          rw [he_inj.extend_apply]
          exact (MonoidHom.mem_ker).mp k.2
        · rw [Function.extend_apply' _ _ _ hx, map_one]
      rw [h1, h2, mul_one]
    · apply (hS.union (Set.finite_range e)).subset
      intro x hx
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_range, not_or, ne_eq, not_not,
        not_exists] at hcon
      obtain ⟨h1, h2⟩ := hcon
      refine hx ?_
      dsimp only
      rw [if_pos h1, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => h2 k hk), one_mul]
    · intro k
      dsimp only
      rw [if_pos (he_notS k), he_inj.extend_apply, one_mul]
  -- Step 6: extend to ψ
  obtain ⟨ψ, ⟨hψc, hψι⟩, -⟩ := huniv B f hfin
  have hψc' : ∀ s : Set B, IsOpen ((ψ : G → B) ⁻¹' s) := isOpen_preimage_of_fibers _ hψc
  -- Step 7: uniqueness gives π ∘ ψ = φ
  have hcomp : π.comp ψ = φ := by
    obtain ⟨φ0, -, huniq⟩ := huniv A (fun x => φ (ι x)) hS
    have e1 := huniq (π.comp ψ) ⟨fun a => hψc' ((π : B → A) ⁻¹' {a}), fun x => by
      rw [MonoidHom.comp_apply, hψι, hfπ]⟩
    have e2 := huniq φ ⟨hφc, fun x => rfl⟩
    rw [e1, e2]
  -- Step 8: surjectivity
  refine ⟨ψ, hψc, ?_, hcomp⟩
  intro b
  obtain ⟨g, hg⟩ := hφs (π b)
  have hπψ : π (ψ g) = π b := by
    have := DFunLike.congr_fun hcomp g
    rw [MonoidHom.comp_apply] at this
    rw [this, hg]
  have hk : (ψ g)⁻¹ * b ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hπψ]
    simp
  refine ⟨g * ι (e ⟨_, hk⟩), ?_⟩
  rw [map_mul, hψι, hfk]
  simp

theorem main : Hypothesis → Result := by
  intro h hfg A B _ _ _ _ π hπ φ hφc hφs
  exact proper_of_free h hfg A B π hπ φ hφc hφs
