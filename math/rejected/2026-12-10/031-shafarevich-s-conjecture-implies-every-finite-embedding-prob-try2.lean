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
/-- `G` is topologically finitely generated. -/
def TopFinGen (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Set G, S.Finite ∧ closure ((Subgroup.closure S : Subgroup G) : Set G) = Set.univ

/-- Every finite embedding problem for `G` has a proper (surjective) solution. -/
def EmbeddingProblemsProperlySolvable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (H H' : Type) [Group H] [Finite H] [Group H'] [Finite H'] (π : H' →* H),
    Function.Surjective π →
    ∀ φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) → Function.Surjective φ →
      ∃ ψ : G →* H', (∀ h : H', IsOpen ((ψ : G → H') ⁻¹' {h})) ∧
        Function.Surjective ψ ∧ π.comp ψ = φ

def Result : Prop :=
  ¬ TopFinGen GalQAb → EmbeddingProblemsProperlySolvable GalQAb

-- @@ Proof
theorem main : Hypothesis → Result := by
  classical
  intro hyp hnfg H H' _ _ _ _ π hπ φ hφc hφs
  obtain ⟨_, _, _, X, ι, hfin, hgen, huniv⟩ := hyp
  -- Step 1: the basis is infinite
  have hXinf : Infinite X := by
    by_contra hX
    rw [not_infinite_iff_finite] at hX
    haveI := hX
    exact hnfg ⟨Set.range ι, Set.finite_range ι, hgen⟩
  haveI := hXinf
  -- Step 2: finite support of φ on the basis, and an injection into its complement
  have hker : IsOpen ((φ.ker : Subgroup GalQAb) : Set GalQAb) := by
    have : ((φ.ker : Subgroup GalQAb) : Set GalQAb) = (φ : GalQAb → H) ⁻¹' {1} := by
      ext x; simp [MonoidHom.mem_ker]
    rw [this]; exact hφc 1
  have hB : {x : X | φ (ι x) ≠ 1}.Finite := by
    have := hfin φ.ker hker
    simpa [MonoidHom.mem_ker] using this
  have hBc : ({x : X | φ (ι x) ≠ 1})ᶜ.Infinite := hB.infinite_compl
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin H'
  let e := Set.Infinite.natEmbedding _ hBc
  obtain ⟨g, hg_inj, hgB⟩ : ∃ g : H' → X, Function.Injective g ∧ ∀ k, φ (ι (g k)) = 1 := by
    refine ⟨fun k => ((e (eqv k : ℕ)) : X), ?_, ?_⟩
    · intro a b h
      apply eqv.injective
      apply Fin.ext
      apply e.injective
      exact Subtype.ext h
    · intro k
      have h := (e (eqv k : ℕ)).2
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at h
      exact h
  -- Step 3: the assignment on the basis
  let s := Function.surjInv hπ
  have hs : ∀ h, π (s h) = h := Function.surjInv_eq hπ
  obtain ⟨f, hf1, hf2⟩ : ∃ f : X → H',
      (∀ k, f (g k) = if π k = 1 then k else 1) ∧
      (∀ x, x ∉ Set.range g → f x = if φ (ι x) = 1 then 1 else s (φ (ι x))) := by
    refine ⟨fun x => if hx : x ∈ Set.range g then (if π hx.choose = 1 then hx.choose else 1)
      else (if φ (ι x) = 1 then 1 else s (φ (ι x))), ?_, ?_⟩
    · intro k
      have hx : g k ∈ Set.range g := ⟨k, rfl⟩
      have hc : hx.choose = k := hg_inj hx.choose_spec
      dsimp only
      rw [dif_pos hx, hc]
    · intro x hx
      dsimp only
      rw [dif_neg hx]
  have hfsupp : {x | f x ≠ 1}.Finite := by
    refine ((Set.finite_range g).union hB).subset ?_
    intro x hx
    by_cases hxg : x ∈ Set.range g
    · exact Or.inl hxg
    · right
      show φ (ι x) ≠ 1
      intro h1
      exact hx (by rw [hf2 x hxg, if_pos h1])
  have hπf : ∀ x, π (f x) = φ (ι x) := by
    intro x
    by_cases hxg : x ∈ Set.range g
    · obtain ⟨k, rfl⟩ := hxg
      rw [hf1]
      split_ifs with hk
      · rw [hk, hgB k]
      · rw [map_one, hgB k]
    · rw [hf2 x hxg]
      split_ifs with h1
      · rw [map_one, h1]
      · exact hs _
  -- Step 4: the lift
  obtain ⟨ψ, ⟨hψc, hψι⟩, -⟩ := huniv H' f hfsupp
  -- Step 5: π ∘ ψ = φ by uniqueness
  have hcomp : ∀ h : H, IsOpen ((π.comp ψ : GalQAb → H) ⁻¹' {h}) := by
    intro h
    have : ((π.comp ψ : GalQAb → H) ⁻¹' {h}) = ⋃ k ∈ (π ⁻¹' {h}), (ψ ⁻¹' {k}) := by
      rw [Set.biUnion_preimage_singleton, MonoidHom.coe_comp, Set.preimage_comp]
    rw [this]
    exact isOpen_biUnion (fun k _ => hψc k)
  obtain ⟨φ0, _, huniq⟩ := huniv H (fun x => φ (ι x)) hB
  have heq : π.comp ψ = φ := by
    have e1 := huniq (π.comp ψ) ⟨hcomp, fun x => by
      show π (ψ (ι x)) = φ (ι x)
      rw [hψι, hπf]⟩
    have e2 := huniq φ ⟨hφc, fun x => rfl⟩
    exact e1.trans e2.symm
  -- Step 6: surjectivity
  refine ⟨ψ, hψc, ?_, heq⟩
  intro k'
  obtain ⟨σ, hσ⟩ := hφs (π k')
  have ha : π (ψ σ) = π k' := by
    have := DFunLike.congr_fun heq σ
    rw [MonoidHom.comp_apply] at this
    rw [this, hσ]
  have hκ : π (k' * (ψ σ)⁻¹) = 1 := by
    rw [map_mul, map_inv, ha, mul_inv_cancel]
  refine ⟨ι (g (k' * (ψ σ)⁻¹)) * σ, ?_⟩
  rw [map_mul, hψι, hf1, if_pos hκ]
  exact inv_mul_cancel_right k' (ψ σ)
