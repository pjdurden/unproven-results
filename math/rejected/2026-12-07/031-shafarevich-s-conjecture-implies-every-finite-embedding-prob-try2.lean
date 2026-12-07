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
/-- Proper solvability of finite embedding problems for `Gal(ℚ̄/ℚ^ab)`, provided it is not
topologically finitely generated: continuous surjections onto a finite quotient `A` of `B`
lift to continuous surjections onto `B`. -/
def Result : Prop :=
  (¬ ∃ s : Finset GalQAb,
      closure ((Subgroup.closure (s : Set GalQAb) : Subgroup GalQAb) : Set GalQAb) = Set.univ) →
  ∀ (A B : Type) [Group A] [Group B] [Finite B] (α : B →* A), Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) → Function.Surjective φ →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧
        Function.Surjective ψ ∧ α.comp ψ = φ

-- @@ Proof
lemma fib_open {G H : Type} [TopologicalSpace G] (g : G → H)
    (h : ∀ y, IsOpen (g ⁻¹' {y})) (s : Set H) : IsOpen (g ⁻¹' s) := by
  have : g ⁻¹' s = ⋃ y ∈ s, g ⁻¹' {y} := by
    ext x; simp
  rw [this]
  exact isOpen_biUnion (fun y _ => h y)

theorem proper_solution {G : Type} [Group G] [TopologicalSpace G] (hG : IsFreeProfinite G)
    (hnfg : ¬ ∃ s : Finset G,
      closure ((Subgroup.closure (s : Set G) : Subgroup G) : Set G) = Set.univ)
    (A B : Type) [Group A] [Group B] [Finite B] (α : B →* A) (hα : Function.Surjective α)
    (φ : G →* A) (hφo : ∀ a : A, IsOpen ((φ : G → A) ⁻¹' {a}))
    (hφs : Function.Surjective φ) :
    ∃ ψ : G →* B, (∀ b : B, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧
      Function.Surjective ψ ∧ α.comp ψ = φ := by
  classical
  obtain ⟨-, -, -, X, ι, hconv, hgen, huniv⟩ := hG
  haveI : Finite A := Finite.of_surjective α hα
  have hXinf : Infinite X := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    haveI := hfin
    apply hnfg
    refine ⟨(Set.finite_range ι).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    exact hgen
  haveI := hXinf
  obtain ⟨S, hS⟩ : ∃ S : Set X, S = {x | ι x ∉ φ.ker} := ⟨_, rfl⟩
  have hmemS : ∀ x, x ∈ S ↔ φ (ι x) ≠ 1 := by
    intro x; rw [hS]; simp [MonoidHom.mem_ker]
  have hkeropen : IsOpen (φ.ker : Set G) := by
    have : (φ.ker : Set G) = (φ : G → A) ⁻¹' {1} := by
      ext x; simp [MonoidHom.mem_ker]
    rw [this]; exact hφo 1
  have hSfin : S.Finite := by
    rw [hS]; exact hconv φ.ker hkeropen
  haveI : Infinite (↥Sᶜ) := hSfin.infinite_compl.to_subtype
  obtain ⟨e⟩ : Nonempty (B ↪ ↥Sᶜ) :=
    ⟨(Finite.equivFin B).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding ↥Sᶜ))⟩
  obtain ⟨sec, hsec⟩ : ∃ sec : A → B, ∀ a, α (sec a) = a :=
    ⟨fun a => (hα a).choose, fun a => (hα a).choose_spec⟩
  obtain ⟨f, hf⟩ : ∃ f : X → B, ∀ x, f x =
      if x ∈ S then sec (φ (ι x)) else
        if h : ∃ b : B, α b = 1 ∧ ((e b : ↥Sᶜ) : X) = x then h.choose else 1 :=
    ⟨_, fun x => rfl⟩
  have hfα : ∀ x, α (f x) = φ (ι x) := by
    intro x
    by_cases hx : x ∈ S
    · rw [hf x, if_pos hx]; exact hsec _
    · have h1 : φ (ι x) = 1 := by
        by_contra h; exact hx ((hmemS x).mpr h)
      rw [hf x, if_neg hx, h1]
      split_ifs with h
      · exact h.choose_spec.1
      · exact map_one α
  have hfsupp : Set.Finite {x | f x ≠ 1} := by
    apply (hSfin.union (Set.finite_range (fun b : B => ((e b : ↥Sᶜ) : X)))).subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · right
      rw [hf x, if_neg hxS] at hx
      split_ifs at hx with h
      · obtain ⟨b, -, hb⟩ := h
        exact ⟨b, hb⟩
      · exact absurd rfl hx
  obtain ⟨ψ, ⟨hψo, hψι⟩, -⟩ := huniv B f hfsupp
  have hφsupp : Set.Finite {x | φ (ι x) ≠ 1} := by
    have : {x | φ (ι x) ≠ 1} = S := by
      ext x; exact (hmemS x).symm
    rw [this]; exact hSfin
  have hcomp : α.comp ψ = φ := by
    obtain ⟨φ0, -, huniq⟩ := huniv A (fun x => φ (ι x)) hφsupp
    have h1 := huniq (α.comp ψ)
      ⟨fun a => by
          show IsOpen ((ψ : G → B) ⁻¹' ((α : B → A) ⁻¹' {a}))
          exact fib_open _ hψo _,
       fun x => by rw [MonoidHom.comp_apply, hψι, hfα]⟩
    have h2 := huniq φ ⟨hφo, fun x => rfl⟩
    rw [h1, h2]
  refine ⟨ψ, hψo, ?_, hcomp⟩
  intro b
  obtain ⟨g, hg⟩ := hφs (α b)
  have hαψ : α (ψ g) = α b := by
    have := DFunLike.congr_fun hcomp g
    simp only [MonoidHom.comp_apply] at this
    rw [this, hg]
  obtain ⟨k, hkdef⟩ : ∃ k : B, k = (ψ g)⁻¹ * b := ⟨_, rfl⟩
  have hk : α k = 1 := by
    rw [hkdef, map_mul, map_inv, hαψ, inv_mul_cancel]
  obtain ⟨x, hx⟩ : ∃ x : X, x = ((e k : ↥Sᶜ) : X) := ⟨_, rfl⟩
  have hxS : x ∉ S := by
    rw [hx]; exact (e k).2
  have hfx : f x = k := by
    have h : ∃ b' : B, α b' = 1 ∧ ((e b' : ↥Sᶜ) : X) = x := ⟨k, hk, hx.symm⟩
    rw [hf x, if_neg hxS, dif_pos h]
    exact e.injective (Subtype.ext (h.choose_spec.2.trans hx))
  refine ⟨g * ι x, ?_⟩
  rw [map_mul, hψι, hfx, hkdef, mul_inv_cancel_left]

theorem main : Hypothesis → Result := by
  intro hH hnfg A B _ _ _ α hα φ hφo hφs
  exact proper_solution hH hnfg A B α hα φ hφo hφs
