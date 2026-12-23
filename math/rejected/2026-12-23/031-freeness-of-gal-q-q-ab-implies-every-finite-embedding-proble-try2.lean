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
/-- Continuity of a homomorphism into a discrete group: all fibres are open. -/
def IsContHom {G H : Type} [Group G] [TopologicalSpace G] [Group H] (φ : G →* H) : Prop :=
  ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})

/-- If `ℚ^ab` has infinitely many quadratic characters, then every finite embedding problem
for its absolute Galois group has a proper (surjective) continuous solution. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) | IsContHom χ} →
  ∀ (H Q : Type) [Group H] [Group Q] [Finite H] [Finite Q] (α : H →* Q) (φ : GalQAb →* Q),
    Function.Surjective α → Function.Surjective φ → IsContHom φ →
    ∃ ψ : GalQAb →* H, IsContHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ

-- @@ Proof
theorem comp_open {G H Q : Type} [Group G] [TopologicalSpace G] [Group H] [Group Q]
    (ψ : G →* H) (α : H →* Q) (hψ : ∀ h : H, IsOpen ((ψ : G → H) ⁻¹' {h})) (q : Q) :
    IsOpen (((α.comp ψ : G →* Q) : G → Q) ⁻¹' {q}) := by
  have : ((α.comp ψ : G →* Q) : G → Q) ⁻¹' {q} = ⋃ h : {h : H // α h = q}, (ψ : G → H) ⁻¹' {h.1} := by
    ext g
    constructor
    · intro hg
      exact Set.mem_iUnion.2 ⟨⟨ψ g, by simpa using hg⟩, by simp⟩
    · intro hg
      obtain ⟨⟨h, hh⟩, hg'⟩ := Set.mem_iUnion.1 hg
      have h2 : ψ g = h := by simpa using hg'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, MonoidHom.comp_apply, h2, hh]
  rw [this]
  exact isOpen_iUnion fun h => hψ h.1

theorem X_infinite {G : Type} [Group G] [TopologicalSpace G] {X : Type} (ι : X → G)
    (hfree : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (hinf : Set.Infinite {χ : G →* Multiplicative (ZMod 2) | IsContHom χ}) : Infinite X := by
  by_contra hX
  rw [not_infinite_iff_finite] at hX
  have := hX
  have hinj : Set.InjOn (fun χ : G →* Multiplicative (ZMod 2) => fun x => χ (ι x))
      {χ | IsContHom χ} := by
    intro χ1 h1 χ2 h2 heq
    obtain ⟨φ0, -, huniq⟩ := hfree (Multiplicative (ZMod 2)) (fun x => χ1 (ι x)) (Set.toFinite _)
    have e1 := huniq χ1 ⟨h1, fun x => rfl⟩
    have e2 := huniq χ2 ⟨h2, fun x => (congrFun heq x).symm⟩
    rw [e1, e2]
  exact hinf (Set.Finite.of_finite_image (Set.toFinite _) hinj)

theorem proper_solution {G : Type} [Group G] [TopologicalSpace G] {X : Type} [Infinite X]
    (ι : X → G)
    (hopen : ∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U})
    (hfree : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (H Q : Type) [Group H] [Group Q] [Finite H] [Finite Q] (α : H →* Q) (φ : G →* Q)
    (hα : Function.Surjective α) (hφ : Function.Surjective φ)
    (hφc : ∀ q : Q, IsOpen ((φ : G → Q) ⁻¹' {q})) :
    ∃ ψ : G →* H, (∀ h : H, IsOpen ((ψ : G → H) ⁻¹' {h})) ∧ Function.Surjective ψ ∧
      α.comp ψ = φ := by
  classical
  obtain ⟨S, hSeq⟩ : ∃ S : Set X, S = {x | φ (ι x) ≠ 1} := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ S ↔ φ (ι x) ≠ 1 := by
    intro x; rw [hSeq]; exact Iff.rfl
  have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    have : ((φ.ker : Subgroup G) : Set G) = (φ : G → Q) ⁻¹' {1} := by
      ext g; simp [MonoidHom.mem_ker]
    rw [this]; exact hφc 1
  have hS : S.Finite := by
    rw [hSeq]
    have := hopen φ.ker hker
    simpa [MonoidHom.mem_ker] using this
  have hT : (Sᶜ).Infinite := hS.infinite_compl
  let emb := Set.Infinite.natEmbedding _ hT
  let eqv := Finite.equivFin α.ker
  let e : α.ker → X := fun n => (emb ((eqv n : Fin _) : ℕ)).1
  have he : Function.Injective e := by
    intro a b hab
    have h1 := Subtype.val_injective hab
    have h2 := emb.injective h1
    have h3 := Fin.val_injective h2
    exact eqv.injective h3
  have heS : ∀ n, e n ∉ S := fun n => (emb ((eqv n : Fin _) : ℕ)).2
  let lift : Q → H := fun q => (hα q).choose
  have hlift : ∀ q, α (lift q) = q := fun q => (hα q).choose_spec
  let f : X → H := fun x =>
    if x ∈ S then lift (φ (ι x)) else if h : ∃ n, e n = x then (h.choose).1 else 1
  have hf1 : ∀ x, α (f x) = φ (ι x) := by
    intro x
    simp only [f]
    split_ifs with h1 h2
    · exact hlift _
    · have hφ1 : φ (ι x) = 1 := by
        by_contra hc; exact h1 ((hmem x).2 hc)
      rw [hφ1]; exact (MonoidHom.mem_ker).1 h2.choose.2
    · have hφ1 : φ (ι x) = 1 := by
        by_contra hc; exact h1 ((hmem x).2 hc)
      rw [hφ1, map_one]
  have hf2 : ∀ n, f (e n) = n := by
    intro n
    simp only [f]
    split_ifs with h1 h2
    · exact absurd h1 (heS n)
    · exact congrArg Subtype.val (he h2.choose_spec)
    · exact (h2 ⟨n, rfl⟩).elim
  have hfin : Set.Finite {x | f x ≠ 1} := by
    apply (hS.union (Set.finite_range e)).subset
    intro x hx
    by_cases h1 : x ∈ S
    · exact Or.inl h1
    · right
      by_contra h2
      have hx' : f x ≠ 1 := hx
      apply hx'
      simp only [f]
      rw [if_neg h1, dif_neg (fun h => h2 (Set.mem_range.2 h))]
  obtain ⟨ψ, ⟨hψc, hψι⟩, -⟩ := hfree H f hfin
  have hcompc : ∀ q, IsOpen (((α.comp ψ : G →* Q) : G → Q) ⁻¹' {q}) := comp_open ψ α hψc
  have hcomp : α.comp ψ = φ := by
    obtain ⟨φ0, -, huniq⟩ := hfree Q (fun x => φ (ι x))
      (hS.subset (fun x hx => (hmem x).2 hx))
    rw [huniq φ ⟨hφc, fun x => rfl⟩]
    exact huniq _ ⟨hcompc, fun x => by
      show α (ψ (ι x)) = φ (ι x)
      rw [hψι, hf1]⟩
  refine ⟨ψ, hψc, ?_, hcomp⟩
  intro h
  obtain ⟨g, hg⟩ := hφ (α h)
  have hαψ : α (ψ g) = α h := by
    rw [← hg]; exact DFunLike.congr_fun hcomp g
  have hn : (ψ g)⁻¹ * h ∈ α.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hαψ, inv_mul_cancel]
  refine ⟨g * ι (e ⟨_, hn⟩), ?_⟩
  rw [map_mul, hψι, hf2]
  exact mul_inv_cancel_left _ _

theorem main : Hypothesis → Result := by
  intro hyp hinf H Q _ _ _ _ α φ hα hφ hφc
  unfold Hypothesis IsFreeProfinite at hyp
  obtain ⟨-, -, -, X, ι, hopen, -, hfree⟩ := hyp
  haveI : Infinite X := X_infinite ι hfree hinf
  exact proper_solution ι hopen hfree H Q α φ hα hφ hφc
