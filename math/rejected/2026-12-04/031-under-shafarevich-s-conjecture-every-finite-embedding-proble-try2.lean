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
/-- A homomorphism out of `Gal(ℚ̄/ℚ^ab)` into a discrete group is continuous. -/
def IsContinuousHom {A : Type} [Group A] (φ : GalQAb →* A) : Prop :=
  ∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})

/-- If `ℚ^ab` has infinitely many quadratic characters, then every finite embedding problem
for `ℚ^ab` has a proper (surjective) solution. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) | IsContinuousHom χ} →
  ∀ (A B : Type) [Group A] [Finite A] [Group B] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, IsContinuousHom φ → Function.Surjective φ →
      ∃ ψ : GalQAb →* B, IsContinuousHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ

-- @@ Proof
lemma preimage_isOpen_of_fibres {G H : Type} [TopologicalSpace G] (ψ : G → H)
    (h : ∀ b, IsOpen (ψ ⁻¹' {b})) (T : Set H) : IsOpen (ψ ⁻¹' T) := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨ψ ⁻¹' {ψ g}, ?_, h _, Set.mem_singleton (ψ g)⟩
  intro y hy
  have hy' : ψ y = ψ g := Set.mem_singleton_iff.mp hy
  show ψ y ∈ T
  rw [hy']
  exact hg

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis IsFreeProfinite at hH
  obtain ⟨-, -, -, X, ι, hconv, -, huniv⟩ := hH
  unfold Result
  intro hinf A B iA fA iB fB α hα φ hφo hφs
  unfold IsContinuousHom at hinf hφo ⊢
  classical
  -- Step 2: the generating set is infinite
  have hXinf : Infinite X := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    refine Set.not_infinite.mpr ?_ hinf
    refine Set.Finite.of_finite_image
      (f := fun χ : GalQAb →* Multiplicative (ZMod 2) =>
        (χ : GalQAb → Multiplicative (ZMod 2)) ∘ ι) (Set.toFinite _) ?_
    intro χ1 h1 χ2 h2 heq
    have heq' : (χ1 : GalQAb → Multiplicative (ZMod 2)) ∘ ι
        = (χ2 : GalQAb → Multiplicative (ZMod 2)) ∘ ι := heq
    have hsupp : Set.Finite
        {x | ((χ1 : GalQAb → Multiplicative (ZMod 2)) ∘ ι) x ≠ 1} := Set.toFinite _
    exact (huniv (Multiplicative (ZMod 2)) _ hsupp).unique ⟨h1, fun x => rfl⟩
      ⟨h2, fun x => (congrFun heq' x).symm⟩
  -- Step 3: finite support of φ ∘ ι
  have hker : (φ.ker : Set GalQAb) = (φ : GalQAb → A) ⁻¹' {1} := by
    ext g; simp [MonoidHom.mem_ker]
  have hS : Set.Finite {x | ι x ∉ φ.ker} := hconv φ.ker (by rw [hker]; exact hφo 1)
  have hSc : ({x | ι x ∉ φ.ker} : Set X)ᶜ.Infinite := hS.infinite_compl
  -- Step 4: spare generators indexed by ker α
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin α.ker
  let emb := Set.Infinite.natEmbedding _ hSc
  let e : α.ker → X := fun k => (emb (eqv k : ℕ)).1
  have he_inj : Function.Injective e := fun k1 k2 h =>
    eqv.injective (Fin.ext (emb.injective (Subtype.ext h)))
  have he_one : ∀ k, φ (ι (e k)) = 1 := by
    intro k
    have h := (emb (eqv k : ℕ)).2
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not, MonoidHom.mem_ker] at h
    exact h
  -- Step 5: the assignment on generators
  let f : X → B := fun x =>
    if φ (ι x) = 1 then Function.extend e (fun k : α.ker => (k : B)) (fun _ => 1) x
    else Function.surjInv hα (φ (ι x))
  have hf_e : ∀ k, f (e k) = k := by
    intro k
    dsimp only [f]
    rw [if_pos (he_one k), he_inj.extend_apply]
  have hαf : ∀ x, α (f x) = φ (ι x) := by
    intro x
    dsimp only [f]
    split_ifs with h
    · rw [h]
      by_cases hx : ∃ k, e k = x
      · obtain ⟨k, rfl⟩ := hx
        rw [he_inj.extend_apply]
        exact MonoidHom.mem_ker.mp k.2
      · rw [Function.extend_apply' _ _ _ hx]
        exact map_one α
    · exact Function.surjInv_eq hα _
  have hfsupp : Set.Finite {x | f x ≠ 1} := by
    apply (hS.union (Set.finite_range e)).subset
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, MonoidHom.mem_ker,
      Set.mem_range] at hcon
    have h1 : f x = 1 := by
      dsimp only [f]
      rw [if_pos hcon.1, Function.extend_apply' _ _ _ hcon.2]
    exact (show f x ≠ 1 from hx) h1
  -- Step 6: extend by freeness
  obtain ⟨ψ, ⟨hψo, hψι⟩, -⟩ := huniv B f hfsupp
  -- Step 7: α ∘ ψ = φ by uniqueness
  have hcomp : α.comp ψ = φ := by
    have hsuppφ : Set.Finite {x | ((φ : GalQAb → A) ∘ ι) x ≠ 1} :=
      hS.subset (by intro x hx; simpa [MonoidHom.mem_ker] using hx)
    apply (huniv A ((φ : GalQAb → A) ∘ ι) hsuppφ).unique
    · refine ⟨fun a => ?_, fun x => ?_⟩
      · exact preimage_isOpen_of_fibres ψ hψo (α ⁻¹' {a})
      · show α (ψ (ι x)) = φ (ι x)
        rw [hψι, hαf]
    · exact ⟨hφo, fun x => rfl⟩
  -- Step 8: surjectivity
  refine ⟨ψ, hψo, ?_, hcomp⟩
  intro b
  obtain ⟨g, hg⟩ := hφs (α b)
  have hαψ : α (ψ g) = φ g := DFunLike.congr_fun hcomp g
  have hk : (ψ g)⁻¹ * b ∈ α.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hαψ, hg]
    simp
  refine ⟨g * ι (e ⟨_, hk⟩), ?_⟩
  rw [map_mul, hψι, hf_e]
  simp
