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

/-- If `ℚ^ab` has infinitely many quadratic extensions, then every finite embedding problem
for its absolute Galois group has a proper (surjective) solution. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) | FibresOpen χ} →
  ∀ (H E : Type) [Group H] [Finite H] [Group E] [Finite E] (π : E →* H),
    Function.Surjective π → ∀ φ : GalQAb →* H, FibresOpen φ → Function.Surjective φ →
      ∃ ψ : GalQAb →* E, FibresOpen ψ ∧ Function.Surjective ψ ∧ π.comp ψ = φ

-- @@ Proof
theorem X_infinite_of {G : Type} [Group G] [TopologicalSpace G] {X : Type} (ι : X → G)
    (huniv : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (M : Type) [Group M] [Finite M]
    (hinf : Set.Infinite {χ : G →* M | FibresOpen χ}) : Infinite X := by
  by_contra hX
  haveI hX' : Finite X := not_infinite_iff_finite.mp hX
  apply hinf
  refine Set.Finite.of_finite_image (f := fun χ : G →* M => fun x => χ (ι x))
    (Set.toFinite _) ?_
  intro χ₁ h₁ χ₂ h₂ heq
  have hfin : Set.Finite {x | (fun x => χ₁ (ι x)) x ≠ 1} := Set.toFinite _
  exact (huniv M (fun x => χ₁ (ι x)) hfin).unique ⟨h₁, fun x => rfl⟩
    ⟨h₂, fun x => (congrFun heq x).symm⟩

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis IsFreeProfinite at hyp
  unfold Result
  intro hinf H E _ _ _ _ π hπ φ hφ hφs
  obtain ⟨_, _, _, X, ι, hconv, _, huniv⟩ := hyp
  haveI : Infinite X := X_infinite_of ι huniv (Multiplicative (ZMod 2)) hinf
  -- the finite set where `φ ∘ ι` is nontrivial
  have hopen : IsOpen ((φ.ker : Subgroup GalQAb) : Set GalQAb) := by
    have h : ((φ.ker : Subgroup GalQAb) : Set GalQAb) = (φ : GalQAb → H) ⁻¹' {1} := by
      ext g; simp [MonoidHom.mem_ker]
    rw [h]; exact hφ 1
  have hS : Set.Finite {x : X | φ (ι x) ≠ 1} := by
    have h1 := hconv φ.ker hopen
    have h2 : {x : X | φ (ι x) ≠ 1} = {x | ι x ∉ φ.ker} := by
      ext x; simp [MonoidHom.mem_ker]
    rw [h2]; exact h1
  have hT : ({x : X | φ (ι x) ≠ 1}ᶜ).Infinite := hS.infinite_compl
  -- an injection of `ker π` into the complement
  obtain ⟨j, hj, hjS⟩ : ∃ j : π.ker → X, Function.Injective j ∧ ∀ k, φ (ι (j k)) = 1 := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (↥π.ker)
    let emb := Set.Infinite.natEmbedding _ hT
    refine ⟨fun k => (emb ((e k : Fin n) : ℕ) : X), ?_, ?_⟩
    · intro a b hab
      apply e.injective
      apply Fin.ext
      apply emb.injective
      exact Subtype.ext hab
    · intro k
      have h := (emb ((e k : Fin n) : ℕ)).2
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at h
      exact h
  -- a normalized section of `π`
  obtain ⟨L, hL, hL1⟩ : ∃ L : H → E, (∀ h, π (L h) = h) ∧ L 1 = 1 := by
    classical
    refine ⟨fun h => if h = 1 then 1 else Function.surjInv hπ h, ?_, ?_⟩
    · intro h
      by_cases hh : h = 1
      · simp [hh]
      · simp [hh, Function.surjInv_eq hπ]
    · simp
  -- the generator assignment
  obtain ⟨f, hfj, hfo⟩ : ∃ f : X → E, (∀ k, f (j k) = (k : E)) ∧
      (∀ x, (∀ k, j k ≠ x) → f x = L (φ (ι x))) := by
    classical
    refine ⟨fun x => if h : ∃ k, j k = x then ((Classical.choose h : π.ker) : E)
      else L (φ (ι x)), ?_, ?_⟩
    · intro k
      have hex : ∃ k', j k' = j k := ⟨k, rfl⟩
      have hk : Classical.choose hex = k := hj (Classical.choose_spec hex)
      simp only [dif_pos hex, hk]
    · intro x hx
      have hne : ¬ ∃ k, j k = x := fun ⟨k, hk⟩ => hx k hk
      simp only [dif_neg hne]
  have hfin : Set.Finite {x | f x ≠ 1} := by
    apply Set.Finite.subset ((Set.finite_range j).union hS)
    intro x hx
    rw [Set.mem_setOf_eq] at hx
    rw [Set.mem_union, Set.mem_range, Set.mem_setOf_eq]
    by_cases hxr : ∃ k, j k = x
    · exact Or.inl hxr
    · refine Or.inr (fun h1 => hx ?_)
      rw [hfo x (fun k hk => hxr ⟨k, hk⟩), h1, hL1]
  obtain ⟨ψ, ⟨hψo, hψι⟩, -⟩ := huniv E f hfin
  -- `π ∘ ψ` is continuous and agrees with `φ`
  have hcomp_open : ∀ h : H, IsOpen (((π.comp ψ) : GalQAb → H) ⁻¹' {h}) := by
    intro h
    have hh : ((π.comp ψ) : GalQAb → H) ⁻¹' {h} =
        ⋃ e ∈ {e : E | π e = h}, (ψ : GalQAb → E) ⁻¹' {e} := by
      ext g; simp
    rw [hh]
    exact isOpen_biUnion (fun e _ => hψo e)
  have hcomp : π.comp ψ = φ := by
    apply (huniv H (fun x => φ (ι x)) hS).unique
    · refine ⟨hcomp_open, fun x => ?_⟩
      show π (ψ (ι x)) = φ (ι x)
      rw [hψι x]
      by_cases hxr : ∃ k, j k = x
      · obtain ⟨k, rfl⟩ := hxr
        rw [hfj k, hjS k]
        exact (MonoidHom.mem_ker).mp k.2
      · rw [hfo x (fun k hk => hxr ⟨k, hk⟩), hL]
    · exact ⟨hφ, fun x => rfl⟩
  -- surjectivity
  have hker : ∀ k : π.ker, ∃ g, ψ g = (k : E) := by
    intro k
    exact ⟨ι (j k), by rw [hψι, hfj]⟩
  refine ⟨ψ, hψo, ?_, hcomp⟩
  intro e
  obtain ⟨g, hg⟩ := hφs (π e)
  have h1 : π (ψ g) = π e := by
    calc π (ψ g) = (π.comp ψ) g := rfl
      _ = φ g := by rw [hcomp]
      _ = π e := hg
  have h2 : (ψ g)⁻¹ * e ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h1]
    simp
  obtain ⟨g', hg'⟩ := hker ⟨_, h2⟩
  refine ⟨g * g', ?_⟩
  rw [map_mul, hg']
  exact mul_inv_cancel_left (ψ g) e
