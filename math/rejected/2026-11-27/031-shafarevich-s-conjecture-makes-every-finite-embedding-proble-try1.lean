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
/-- Every finite (weak) embedding problem for the absolute Galois group of `ℚ^ab` is solvable:
any continuous homomorphism onto a finite group lifts through any surjection of finite groups. -/
def Result : Prop :=
  ∀ (H H' : Type) [Group H] [Finite H] [Group H'] [Finite H'] (π : H' →* H),
    Function.Surjective π →
    ∀ φ : GalQAb →* H, (∀ h : H, IsOpen ((φ : GalQAb → H) ⁻¹' {h})) →
      ∃ ψ : GalQAb →* H', (∀ h' : H', IsOpen ((ψ : GalQAb → H') ⁻¹' {h'})) ∧
        π.comp ψ = φ

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hyp H H' _ _ _ _ π hπ φ hφ
  obtain ⟨_, _, _, X, ι, hconv, _, hfree⟩ := hyp
  -- a section of π sending 1 to 1
  obtain ⟨s, hs1, hs⟩ : ∃ s : H → H', s 1 = 1 ∧ ∀ h, π (s h) = h := by
    classical
    refine ⟨fun h => if h = 1 then 1 else Classical.choose (hπ h), by simp, fun h => ?_⟩
    by_cases hh : h = 1
    · simp [hh]
    · show π (if h = 1 then 1 else Classical.choose (hπ h)) = h
      rw [if_neg hh]
      exact Classical.choose_spec (hπ h)
  -- the kernel of φ is open
  have hker : IsOpen ((φ.ker : Subgroup GalQAb) : Set GalQAb) := by
    have h1 := hφ 1
    convert h1 using 1
    ext g
    simp [MonoidHom.mem_ker]
  have hfinK := hconv φ.ker hker
  have hfin1 : Set.Finite {x | s (φ (ι x)) ≠ 1} := by
    refine hfinK.subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro hk
    rw [MonoidHom.mem_ker] at hk
    exact hx (by rw [hk, hs1])
  have hfin2 : Set.Finite {x | φ (ι x) ≠ 1} := by
    refine hfinK.subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro hk
    rw [MonoidHom.mem_ker] at hk
    exact hx hk
  obtain ⟨ψ, ⟨hψopen, hψι⟩, _⟩ := hfree H' (fun x => s (φ (ι x))) hfin1
  obtain ⟨φ0, _, huniq⟩ := hfree H (fun x => φ (ι x)) hfin2
  have hopen : ∀ h : H, IsOpen ((π.comp ψ : GalQAb → H) ⁻¹' {h}) := by
    intro h
    have hU : ((π.comp ψ : GalQAb → H) ⁻¹' {h}) =
        ⋃ (h' : H') (_ : π h' = h), (ψ : GalQAb → H') ⁻¹' {h'} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        MonoidHom.coe_comp, Function.comp_apply]
      constructor
      · intro hg
        exact ⟨ψ g, hg, rfl⟩
      · rintro ⟨h', hh', hg⟩
        rw [hg]
        exact hh'
    rw [hU]
    exact isOpen_iUnion fun h' => isOpen_iUnion fun _ => hψopen h'
  refine ⟨ψ, hψopen, ?_⟩
  have e1 := huniq (π.comp ψ) ⟨hopen, fun x => by
    show π (ψ (ι x)) = φ (ι x)
    rw [hψι x]
    exact hs _⟩
  have e2 := huniq φ ⟨hφ, fun x => rfl⟩
  exact e1.trans e2.symm
