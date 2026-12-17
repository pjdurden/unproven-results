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
/-- If `Gal(ℚ̄/ℚ^ab)` has infinitely many continuous homomorphisms to `ℤ/2`, then every finite
embedding problem for it has a proper (surjective) continuous solution. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) |
      ∀ h, IsOpen ((χ : GalQAb → Multiplicative (ZMod 2)) ⁻¹' {h})} →
  ∀ (A B : Type) [Group A] [Group B] [Finite B] (φ : GalQAb →* A) (α : B →* A),
    (∀ a, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) → Function.Surjective φ →
    Function.Surjective α →
    ∃ ψ : GalQAb →* B, (∀ b, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧
      Function.Surjective ψ ∧ α.comp ψ = φ

-- @@ Proof
theorem preimage_isOpen_of_fibres {G B : Type} [TopologicalSpace G] (ψ : G → B)
    (hψ : ∀ b, IsOpen (ψ ⁻¹' {b})) (S : Set B) : IsOpen (ψ ⁻¹' S) := by
  have e : ψ ⁻¹' S = ⋃ b ∈ S, ψ ⁻¹' {b} := by
    ext g; simp
  rw [e]
  exact isOpen_biUnion fun b _ => hψ b

theorem support_finite {G X : Type} [Group G] [TopologicalSpace G] (ι : X → G)
    (hconv : ∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U})
    {H : Type} [Group H] (φ : G →* H) (hφ : ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) :
    Set.Finite {x | φ (ι x) ≠ 1} := by
  have hker : IsOpen ((φ.ker : Subgroup G) : Set G) := by
    have e : ((φ.ker : Subgroup G) : Set G) = (φ : G → H) ⁻¹' {1} := by
      ext g; simp [MonoidHom.mem_ker]
    rw [e]; exact hφ 1
  refine (hconv φ.ker hker).subset ?_
  intro x hx
  simpa [MonoidHom.mem_ker] using hx

theorem free_ext {G X : Type} [Group G] [TopologicalSpace G] (ι : X → G)
    (hconv : ∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U})
    (huniv : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    {H : Type} [Group H] [Finite H] (φ ψ : G →* H)
    (hφ : ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h}))
    (hψ : ∀ h : H, IsOpen ((ψ : G → H) ⁻¹' {h}))
    (heq : ∀ x, φ (ι x) = ψ (ι x)) : φ = ψ := by
  have hfin := support_finite ι hconv φ hφ
  obtain ⟨χ, _, huniq⟩ := huniv H (fun x => φ (ι x)) hfin
  have h1 : φ = χ := huniq φ ⟨hφ, fun x => rfl⟩
  have h2 : ψ = χ := huniq ψ ⟨hψ, fun x => (heq x).symm⟩
  exact h1.trans h2.symm

theorem infinite_of_many {G X : Type} [Group G] [TopologicalSpace G] (ι : X → G)
    (hconv : ∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U})
    (huniv : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    (hS : Set.Infinite {χ : G →* Multiplicative (ZMod 2) |
      ∀ h, IsOpen ((χ : G → Multiplicative (ZMod 2)) ⁻¹' {h})}) : Infinite X := by
  rcases finite_or_infinite X with hX | hX
  · exfalso
    have : Finite X := hX
    have : Finite (Multiplicative (ZMod 2)) := (inferInstance : Finite (ZMod 2))
    have hfin : Set.Finite {χ : G →* Multiplicative (ZMod 2) |
        ∀ h, IsOpen ((χ : G → Multiplicative (ZMod 2)) ⁻¹' {h})} := by
      refine Set.Finite.of_finite_image
        (f := fun (χ : G →* Multiplicative (ZMod 2)) (x : X) => χ (ι x)) (Set.toFinite _) ?_
      intro φ hφ ψ hψ hfg
      exact free_ext ι hconv huniv φ ψ hφ hψ (fun x => congrFun hfg x)
    exact (Set.not_infinite.mpr hfin) hS
  · exact hX

theorem embed_solve {G X : Type} [Group G] [TopologicalSpace G] (ι : X → G) [Infinite X]
    (hconv : ∀ U : Subgroup G, IsOpen (U : Set G) → Set.Finite {x | ι x ∉ U})
    (huniv : ∀ (H : Type) [Group H] [Finite H] (f : X → H), Set.Finite {x | f x ≠ 1} →
      ∃! φ : G →* H, (∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})) ∧ ∀ x, φ (ι x) = f x)
    {A B : Type} [Group A] [Group B] [Finite B] (φ : G →* A) (α : B →* A)
    (hφ : ∀ a, IsOpen ((φ : G → A) ⁻¹' {a})) (hφs : Function.Surjective φ)
    (hα : Function.Surjective α) :
    ∃ ψ : G →* B, (∀ b, IsOpen ((ψ : G → B) ⁻¹' {b})) ∧
      Function.Surjective ψ ∧ α.comp ψ = φ := by
  classical
  have : Finite A := Finite.of_surjective (α : B → A) hα
  have hFfin : Set.Finite {x | φ (ι x) ≠ 1} := support_finite ι hconv φ hφ
  haveI : Infinite ↥({x | φ (ι x) ≠ 1}ᶜ) := hFfin.infinite_compl.to_subtype
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat B
  obtain ⟨j, hj, hjF⟩ : ∃ j : B → X, Function.Injective j ∧ ∀ b, φ (ι (j b)) = 1 := by
    let e := Infinite.natEmbedding (↥({x | φ (ι x) ≠ 1}ᶜ))
    refine ⟨fun b => (e (c b)).1, ?_, ?_⟩
    · intro b b' h
      exact hc (e.injective (Subtype.ext h))
    · intro b
      have h2 : (e (c b)).1 ∈ ({x | φ (ι x) ≠ 1}ᶜ : Set X) := (e (c b)).2
      by_contra hne
      exact h2 hne
  obtain ⟨s, hs1, hs⟩ : ∃ s : A → B, s 1 = 1 ∧ ∀ a, α (s a) = a := by
    refine ⟨fun a => if a = 1 then 1 else Function.surjInv hα a, ?_, ?_⟩
    · show (if (1 : A) = 1 then (1 : B) else Function.surjInv hα 1) = 1
      exact if_pos rfl
    · intro a
      show α (if a = 1 then 1 else Function.surjInv hα a) = a
      by_cases ha : a = 1
      · rw [if_pos ha, map_one, ha]
      · rw [if_neg ha]; exact Function.surjInv_eq hα a
  obtain ⟨g, hgα, hgsupp, hgj⟩ : ∃ g : X → B, (∀ x, α (g x) = φ (ι x)) ∧
      Set.Finite {x | g x ≠ 1} ∧ ∀ b, α b = 1 → g (j b) = b := by
    refine ⟨fun x => if h : ∃ b, j b = x ∧ α b = φ (ι x) then h.choose else s (φ (ι x)),
      ?_, ?_, ?_⟩
    · intro x
      dsimp only
      by_cases h : ∃ b, j b = x ∧ α b = φ (ι x)
      · rw [dif_pos h]; exact h.choose_spec.2
      · rw [dif_neg h]; exact hs _
    · refine (hFfin.union (Set.finite_range j)).subset ?_
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_range, not_or, ne_eq, not_not,
        not_exists] at hcon
      obtain ⟨h1, h2⟩ := hcon
      have hn : ¬ ∃ b, j b = x ∧ α b = φ (ι x) := fun ⟨b, hb, _⟩ => h2 b hb
      exact hx (by rw [dif_neg hn, h1, hs1])
    · intro b hb
      have hcb : ∃ b', j b' = j b ∧ α b' = φ (ι (j b)) := ⟨b, rfl, by rw [hb, hjF b]⟩
      dsimp only
      rw [dif_pos hcb]
      exact hj hcb.choose_spec.1
  obtain ⟨ψ, ⟨hψo, hψι⟩, -⟩ := huniv B g hgsupp
  have hcomp : α.comp ψ = φ := by
    refine free_ext ι hconv huniv _ _ ?_ hφ ?_
    · intro a
      rw [MonoidHom.coe_comp, Set.preimage_comp]
      exact preimage_isOpen_of_fibres _ hψo _
    · intro x
      rw [MonoidHom.comp_apply, hψι, hgα]
  refine ⟨ψ, hψo, ?_, hcomp⟩
  intro b
  obtain ⟨g0, hg0⟩ := hφs (α b)
  have hα0 : α (ψ g0) = α b := by
    rw [← hg0, ← hcomp, MonoidHom.comp_apply]
  have hk : α ((ψ g0)⁻¹ * b) = 1 := by
    simp [map_mul, map_inv, hα0]
  refine ⟨g0 * ι (j ((ψ g0)⁻¹ * b)), ?_⟩
  rw [map_mul, hψι, hgj _ hk, mul_inv_cancel_left]

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis IsFreeProfinite at h
  obtain ⟨_, _, _, X, ι, hconv, _, huniv⟩ := h
  unfold Result
  intro hS A B _ _ _ φ α hφ hφs hα
  haveI : Infinite X := infinite_of_many ι hconv huniv hS
  exact embed_solve ι hconv huniv φ α hφ hφs hα
