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
/-- Continuous homomorphisms from `G` to a discrete group `H`. -/
abbrev ContHom (G : Type) [Group G] [TopologicalSpace G] (H : Type) [Group H] : Type :=
  {φ : G →* H // ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})}

/-- Either `G_{ℚ^ab}` counts homomorphisms into finite groups like a free group of finite rank,
or every finite embedding problem for `G_{ℚ^ab}` has a proper (surjective) solution. -/
def Result : Prop :=
  (∃ n : ℕ, ∀ (H : Type) [Group H] [Finite H],
      Nat.card (ContHom GalQAb H) = Nat.card H ^ n) ∨
  (∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B),
    Function.Surjective π →
    ∀ φ : GalQAb →* B, (∀ b : B, IsOpen ((φ : GalQAb → B) ⁻¹' {b})) →
      Function.Surjective φ →
      ∃ ψ : GalQAb →* A, (∀ a : A, IsOpen ((ψ : GalQAb → A) ⁻¹' {a})) ∧
        Function.Surjective ψ ∧ π.comp ψ = φ)

-- @@ Proof
theorem preimage_isOpen_of_fibers {G H : Type} [TopologicalSpace G] (ψ : G → H)
    (h : ∀ a, IsOpen (ψ ⁻¹' {a})) (T : Set H) : IsOpen (ψ ⁻¹' T) := by
  have : ψ ⁻¹' T = ⋃ a ∈ T, ψ ⁻¹' {a} := by
    ext x; simp
  rw [this]
  exact isOpen_biUnion (fun a _ => h a)

theorem card_contHom_of_finite {G : Type} [Group G] [TopologicalSpace G]
    {X : Type} [Finite X] (ι : X → G)
    (hU : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (H : Type) [Group H] [Finite H] :
    Nat.card (ContHom G H) = Nat.card H ^ Nat.card X := by
  let R : ContHom G H → (X → H) := fun φ x => φ.1 (ι x)
  have hR : Function.Bijective R := by
    constructor
    · intro φ₁ φ₂ h
      apply Subtype.ext
      exact (hU H (R φ₁) (Set.toFinite _)).unique ⟨φ₁.2, fun x => rfl⟩
        ⟨φ₂.2, fun x => (congrFun h x).symm⟩
    · intro f
      obtain ⟨ψ, ⟨ho, hψ⟩, _⟩ := hU H f (Set.toFinite _)
      exact ⟨⟨ψ, ho⟩, funext hψ⟩
  rw [Nat.card_congr (Equiv.ofBijective R hR), Nat.card_fun]

theorem embedding_of_infinite {G : Type} [Group G] [TopologicalSpace G]
    {X : Type} [Infinite X] (ι : X → G)
    (hX : ∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U})
    (hU : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B)
    (hπ : Function.Surjective π)
    (φ : G →* B) (hφ : ∀ b : B, IsOpen ((φ : G → B) ⁻¹' {b}))
    (hφs : Function.Surjective φ) :
    ∃ ψ : G →* A, (∀ a : A, IsOpen ((ψ : G → A) ⁻¹' {a})) ∧
      Function.Surjective ψ ∧ π.comp ψ = φ := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : X → B, ∀ x, f x = φ (ι x) := ⟨_, fun _ => rfl⟩
  have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    have : ((φ.ker : Subgroup G) : Set G) = (φ : G → B) ⁻¹' {1} := by
      ext y; simp [MonoidHom.mem_ker]
    rw [this]; exact hφ 1
  have hS : Set.Finite {x | f x ≠ 1} := by
    refine (hX φ.ker hker).subset (fun x hx => ?_)
    simp only [Set.mem_setOf_eq, hf] at hx
    simpa [MonoidHom.mem_ker] using hx
  have hinf : ({x | f x ≠ 1}ᶜ : Set X).Infinite := hS.infinite_compl
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin π.ker
  let N := Set.Infinite.natEmbedding _ hinf
  let e : π.ker → X := fun k => ((N ((eqv k : Fin n) : ℕ)) : X)
  have he_inj : Function.Injective e := by
    intro k₁ k₂ h
    apply eqv.injective
    apply Fin.val_injective
    apply N.injective
    exact Subtype.val_injective h
  have he_mem : ∀ k, f (e k) = 1 := by
    intro k
    have := (N ((eqv k : Fin n) : ℕ)).2
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at this
    exact this
  let s : B → A := fun b => if b = 1 then 1 else Function.surjInv hπ b
  have hs : ∀ b, π (s b) = b := by
    intro b
    by_cases hb : b = 1
    · simp [s, hb]
    · simp only [s, if_neg hb]
      exact Function.surjInv_eq hπ b
  have hs1 : s 1 = 1 := by simp [s]
  let g : X → A := fun x => if h : ∃ k, e k = x then (h.choose : A) else s (f x)
  have hg_e : ∀ k, g (e k) = k := by
    intro k
    have hex : ∃ k', e k' = e k := ⟨k, rfl⟩
    have h1 : g (e k) = (hex.choose : A) := dif_pos hex
    rw [h1]
    exact congrArg Subtype.val (he_inj hex.choose_spec)
  have hg_supp : {x | g x ≠ 1} ⊆ {x | f x ≠ 1} ∪ Set.range e := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_range, not_or, not_not,
      not_exists] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 : g x = s (f x) := dif_neg (fun ⟨k, hk⟩ => h2 k hk)
    exact hx (by rw [h3, h1, hs1])
  have hgfin : Set.Finite {x | g x ≠ 1} := (hS.union (Set.finite_range e)).subset hg_supp
  obtain ⟨ψ, ⟨hψo, hψ⟩, _⟩ := hU A g hgfin
  have hcomp : π.comp ψ = φ := by
    refine (hU B f hS).unique ⟨fun b => ?_, fun x => ?_⟩ ⟨hφ, fun x => (hf x).symm⟩
    · rw [MonoidHom.coe_comp, Set.preimage_comp]
      exact preimage_isOpen_of_fibers _ hψo _
    · show π (ψ (ι x)) = f x
      rw [hψ x]
      by_cases h : ∃ k, e k = x
      · obtain ⟨k, rfl⟩ := h
        rw [hg_e k, he_mem k]
        exact MonoidHom.mem_ker.mp k.2
      · have h3 : g x = s (f x) := dif_neg h
        rw [h3, hs]
  refine ⟨ψ, hψo, ?_, hcomp⟩
  intro a
  obtain ⟨y, hy⟩ := hφs (π a)
  have h1 : π (ψ y) = φ y := DFunLike.congr_fun hcomp y
  have hk : (ψ y)⁻¹ * a ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h1, hy]
    simp
  refine ⟨y * ι (e ⟨_, hk⟩), ?_⟩
  rw [map_mul, hψ, hg_e]
  simp

theorem main : Hypothesis → Result := by
  rintro ⟨_, _, _, X, ι, hX, _, hU⟩
  cases finite_or_infinite X with
  | inl hfin =>
    exact Or.inl ⟨Nat.card X, fun H _ _ => card_contHom_of_finite ι hU H⟩
  | inr hinf =>
    exact Or.inr (fun A B _ _ _ _ π hπ φ hφ hφs =>
      embedding_of_infinite ι hX hU A B π hπ φ hφ hφs)
