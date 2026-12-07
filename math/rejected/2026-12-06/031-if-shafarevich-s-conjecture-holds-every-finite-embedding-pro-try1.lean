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
/-- A homomorphism into a finite discrete group is continuous iff all fibres are open. -/
def FibresOpen {G K : Type} [Group G] [TopologicalSpace G] [Group K] (φ : G →* K) : Prop :=
  ∀ k : K, IsOpen ((φ : G → K) ⁻¹' {k})

/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` is weakly solvable,
i.e. this group is projective. -/
def Result : Prop :=
  ∀ (H E : Type) [Group H] [Finite H] [Group E] [Finite E] (π : E →* H),
    Function.Surjective π → ∀ φ : GalQAb →* H, FibresOpen φ →
      ∃ ψ : GalQAb →* E, FibresOpen ψ ∧ π.comp ψ = φ

-- @@ Proof
theorem projective_of_free {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsFreeProfinite G)
    (H E : Type) [Group H] [Finite H] [Group E] [Finite E] (π : E →* H)
    (hπ : Function.Surjective π) (φ : G →* H) (hφ : FibresOpen φ) :
    ∃ ψ : G →* E, FibresOpen ψ ∧ π.comp ψ = φ := by
  classical
  obtain ⟨_, _, _, X, ι, hopen, _, huniv⟩ := hG
  have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    have hset : ((φ.ker : Subgroup G) : Set G) = (φ : G → H) ⁻¹' {1} := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [hset]
    exact hφ 1
  have hfin : Set.Finite {x | φ (ι x) ≠ 1} := by
    apply (hopen φ.ker hker).subset
    intro x hx
    exact fun hk => hx (MonoidHom.mem_ker.mp hk)
  choose g hg using hπ
  have hlift : ∀ h : H, π (if h = 1 then 1 else g h) = h := by
    intro h
    by_cases h1 : h = 1
    · rw [if_pos h1, map_one, h1]
    · rw [if_neg h1]
      exact hg h
  have hf : Set.Finite {x | (fun x : X => if φ (ι x) = 1 then (1 : E) else g (φ (ι x))) x ≠ 1} := by
    apply hfin.subset
    intro x hx h1
    apply hx
    show (if φ (ι x) = 1 then (1 : E) else g (φ (ι x))) = 1
    rw [if_pos h1]
  obtain ⟨ψ, ⟨hψc, hψι⟩, _⟩ := huniv E _ hf
  have hψopen : ∀ S : Set E, IsOpen ((ψ : G → E) ⁻¹' S) := by
    intro S
    rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
    exact isOpen_biUnion (fun e _ => hψc e)
  refine ⟨ψ, hψc, ?_⟩
  obtain ⟨φ', _, huniq⟩ := huniv H (fun x => φ (ι x)) hfin
  have hcc : ∀ h : H, IsOpen ((π.comp ψ : G → H) ⁻¹' {h}) := by
    intro h
    exact hψopen ((π : E → H) ⁻¹' {h})
  have hci : ∀ x, (π.comp ψ) (ι x) = (fun x => φ (ι x)) x := by
    intro x
    rw [MonoidHom.comp_apply, hψι x]
    exact hlift _
  have e1 : π.comp ψ = φ' := huniq _ ⟨hcc, hci⟩
  have e2 : φ = φ' := huniq φ ⟨hφ, fun x => rfl⟩
  exact e1.trans e2.symm

theorem main : Hypothesis → Result := by
  intro hyp H E _ _ _ _ π hπ φ hφ
  exact projective_of_free hyp H E π hπ φ hφ
