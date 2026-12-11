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
/-- Projectivity of the absolute Galois group of `ℚ^ab`: every finite embedding problem
has a weak solution (a continuous lift through any surjection of finite groups). -/
def Result : Prop :=
  ∀ (H H' : Type) [Group H] [Finite H] [Group H'] [Finite H'] (π : H' →* H),
    Function.Surjective π →
    ∀ φ : GalQAb →* H, (∀ h : H, IsOpen ((φ : GalQAb → H) ⁻¹' {h})) →
      ∃ ψ : GalQAb →* H', (∀ h : H', IsOpen ((ψ : GalQAb → H') ⁻¹' {h})) ∧
        π.comp ψ = φ

-- @@ Proof
theorem main : Hypothesis → Result := by
  classical
  intro hyp
  obtain ⟨_, _, _, X, ι, hconv, _, hU⟩ := hyp
  intro H H' _ _ _ _ π hπ φ hφ
  -- the kernel of φ is open
  have hk : IsOpen ((φ.ker : Subgroup GalQAb) : Set GalQAb) := by
    have e : ((φ.ker : Subgroup GalQAb) : Set GalQAb) = (φ : GalQAb → H) ⁻¹' {1} := by
      ext y
      simp [MonoidHom.mem_ker]
    rw [e]
    exact hφ 1
  have hgfin : {x | φ (ι x) ≠ 1}.Finite := by
    refine (hconv _ hk).subset ?_
    intro x hx
    simpa [MonoidHom.mem_ker] using hx
  -- choose lifts of the images of the generators
  choose s hs using hπ
  obtain ⟨f, hf, hf1⟩ : ∃ f : X → H', (∀ x, π (f x) = φ (ι x)) ∧
      ∀ x, φ (ι x) = 1 → f x = 1 :=
    ⟨fun x => if φ (ι x) = 1 then 1 else s (φ (ι x)),
     fun x => by
       by_cases h : φ (ι x) = 1
       · simp [h]
       · simp [h, hs],
     fun x h => by simp [h]⟩
  have hfin : {x | f x ≠ 1}.Finite := by
    refine hgfin.subset ?_
    intro x hx
    have hx' : f x ≠ 1 := hx
    show φ (ι x) ≠ 1
    intro h
    exact hx' (hf1 x h)
  obtain ⟨ψ, ⟨hψo, hψι⟩, _⟩ := hU H' f hfin
  -- ψ is continuous into a discrete group
  have hopen : ∀ T : Set H', IsOpen ((ψ : GalQAb → H') ⁻¹' T) := by
    intro T
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(ψ : GalQAb → H') ⁻¹' {ψ g}, ?_, hψo _, ?_⟩
    · intro y hy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
      rw [hy]
      exact hg
    · show ψ g ∈ ({ψ g} : Set H')
      exact Set.mem_singleton _
  have hcont : ∀ h : H, IsOpen (((π.comp ψ : GalQAb →* H) : GalQAb → H) ⁻¹' {h}) := by
    intro h
    have e : ((π.comp ψ : GalQAb →* H) : GalQAb → H) ⁻¹' {h}
        = (ψ : GalQAb → H') ⁻¹' ((π : H' → H) ⁻¹' {h}) := by
      ext y
      simp
    rw [e]
    exact hopen _
  have hcomp : ∀ x, (π.comp ψ) (ι x) = φ (ι x) := by
    intro x
    rw [MonoidHom.comp_apply, hψι]
    exact hf x
  refine ⟨ψ, hψo, ?_⟩
  exact (hU H (fun x => φ (ι x)) hgfin).unique ⟨hcont, hcomp⟩ ⟨hφ, fun x => rfl⟩
