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
/-- A homomorphism into a group regarded as discrete is continuous exactly when the
preimage of every point is open. -/
def IsLocallyConstantHom {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    (φ : G →* H) : Prop :=
  ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})

/-- A topological group is topologically finitely generated if some finite subset
generates a dense subgroup. -/
def TopFinGen (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Set G, S.Finite ∧
    closure ((Subgroup.closure S : Subgroup G) : Set G) = Set.univ

/-- Proper solvability of finite embedding problems over `ℚ^ab`: assuming the absolute
Galois group of `ℚ^ab` is not topologically finitely generated, for every surjection
`π : A → B` of finite groups and every continuous surjection `φ` onto `B` there is a
*surjective* continuous `ψ` onto `A` with `π ∘ ψ = φ`. -/
def Result : Prop :=
  ¬ TopFinGen GalQAb →
    ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B),
      Function.Surjective π →
        ∀ φ : GalQAb →* B, IsLocallyConstantHom φ → Function.Surjective φ →
          ∃ ψ : GalQAb →* A, IsLocallyConstantHom ψ ∧ Function.Surjective ψ ∧
            π.comp ψ = φ

-- @@ Proof
/-- Post-composing a locally constant homomorphism with any homomorphism keeps it
locally constant. -/
theorem isLocallyConstantHom_comp {G A B : Type} [Group G] [TopologicalSpace G]
    [Group A] [Group B] (ψ : G →* A) (π : A →* B)
    (hψ : IsLocallyConstantHom ψ) : IsLocallyConstantHom (π.comp ψ) := by
  intro b
  have hset : ((π.comp ψ : G →* B) : G → B) ⁻¹' {b}
      = ⋃ a ∈ ((π : A → B) ⁻¹' {b}), (ψ : G → A) ⁻¹' {a} := by
    apply Set.eq_of_subset_of_subset
    · intro x hx
      refine Set.mem_biUnion (show ψ x ∈ (π : A → B) ⁻¹' {b} from ?_) rfl
      simpa using hx
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
      have h1 : ψ x = a := hxa
      have h2 : π a = b := ha
      show (π.comp ψ) x ∈ ({b} : Set B)
      simp [MonoidHom.comp_apply, h1, h2]
  rw [hset]
  exact isOpen_biUnion fun a _ => hψ a

/-- Main construction: a free profinite group that is not topologically finitely
generated solves every finite embedding problem properly. -/
theorem properSolution_of_isFreeProfinite {G : Type} [Group G] [TopologicalSpace G]
    (hfree : IsFreeProfinite G) (hnfg : ¬ TopFinGen G)
    (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B)
    (hπ : Function.Surjective π) (φ : G →* B) (hφ : IsLocallyConstantHom φ)
    (hφs : Function.Surjective φ) :
    ∃ ψ : G →* A, IsLocallyConstantHom ψ ∧ Function.Surjective ψ ∧ π.comp ψ = φ := by
  classical
  obtain ⟨-, -, -, X, ι, hconv, hdense, huniv⟩ := hfree
  -- Step 1/2: the generating set is infinite.
  haveI hXinf : Infinite X := by
    rw [← not_finite_iff_infinite]
    intro hfin
    haveI := hfin
    exact hnfg ⟨Set.range ι, Set.finite_range ι, hdense⟩
  -- Step 3: almost all generators are killed by `φ`.
  have hopen : IsOpen ((MonoidHom.ker φ : Subgroup G) : Set G) := by
    have hco : ((MonoidHom.ker φ : Subgroup G) : Set G) = (φ : G → B) ⁻¹' {1} := by
      ext x
      simp [MonoidHom.mem_ker]
    rw [hco]
    exact hφ 1
  have hSfin : {x : X | φ (ι x) ≠ 1}.Finite := by
    have hfin := hconv (MonoidHom.ker φ) hopen
    simpa [MonoidHom.mem_ker] using hfin
  -- Step 4: embed the finite group `ker π` into the unused generators.
  have hcompl : (({x : X | φ (ι x) ≠ 1})ᶜ).Infinite := hSfin.infinite_compl
  obtain ⟨m, hm⟩ := Finite.exists_equiv_fin ↥(MonoidHom.ker π)
  obtain ⟨eqv⟩ := hm
  have j : ↥(MonoidHom.ker π) ↪ ℕ :=
    ⟨fun c => ((eqv c : Fin m) : ℕ), by
      intro c₁ c₂ h
      exact eqv.injective (Fin.val_injective h)⟩
  have kemb : ↥(MonoidHom.ker π) ↪ (({x : X | φ (ι x) ≠ 1})ᶜ : Set X) :=
    j.trans hcompl.natEmbedding
  have hkinj : ∀ c₁ c₂ : ↥(MonoidHom.ker π),
      ((kemb c₁ : X)) = ((kemb c₂ : X)) → c₁ = c₂ := by
    intro c₁ c₂ h
    exact kemb.injective (Subtype.ext h)
  have hknotS : ∀ c : ↥(MonoidHom.ker π), φ (ι (kemb c : X)) = 1 := by
    intro c
    simpa using (kemb c).2
  -- Step 5: the prescribed values on generators.
  choose lift hliftπ using hπ
  obtain ⟨g, hgdef⟩ : ∃ g : X → A, ∀ x : X,
      g x = if φ (ι x) ≠ 1 then lift (φ (ι x))
            else if h : ∃ c : ↥(MonoidHom.ker π), ((kemb c : X)) = x then
              ((h.choose : A)) else 1 :=
    ⟨_, fun _ => rfl⟩
  have hg1 : ∀ x : X, π (g x) = φ (ι x) := by
    intro x
    by_cases hx : φ (ι x) ≠ 1
    · rw [hgdef, if_pos hx]
      exact hliftπ _
    · rw [hgdef, if_neg hx]
      have hx' : φ (ι x) = 1 := not_not.mp hx
      by_cases hc : ∃ c : ↥(MonoidHom.ker π), ((kemb c : X)) = x
      · rw [dif_pos hc]
        have hmem : ((hc.choose : A)) ∈ MonoidHom.ker π := hc.choose.2
        rw [MonoidHom.mem_ker] at hmem
        rw [hmem, hx']
      · rw [dif_neg hc, map_one, hx']
  have hgker : ∀ c : ↥(MonoidHom.ker π), g ((kemb c : X)) = (c : A) := by
    intro c
    have hx : ¬ (φ (ι (kemb c : X)) ≠ 1) := not_not.mpr (hknotS c)
    have hc : ∃ c' : ↥(MonoidHom.ker π), ((kemb c' : X)) = ((kemb c : X)) := ⟨c, rfl⟩
    rw [hgdef, if_neg hx, dif_pos hc]
    rw [show hc.choose = c from hkinj _ _ hc.choose_spec]
  have hgsupp : {x : X | g x ≠ 1}.Finite := by
    refine Set.Finite.subset
      (hSfin.union (Set.finite_range (fun c : ↥(MonoidHom.ker π) => (kemb c : X)))) ?_
    intro x hx
    by_contra hmem
    simp only [Set.mem_union, not_or] at hmem
    obtain ⟨h1, h2⟩ := hmem
    apply hx
    have hx1 : ¬ (φ (ι x) ≠ 1) := h1
    have hx2 : ¬ ∃ c : ↥(MonoidHom.ker π), ((kemb c : X)) = x := by
      rintro ⟨c, hc⟩
      exact h2 ⟨c, hc⟩
    rw [hgdef, if_neg hx1, dif_neg hx2]
  -- Step 6: the free group's universal property produces `ψ`.
  obtain ⟨ψ, ⟨hψopen, hψι⟩, -⟩ := huniv A g hgsupp
  -- Step 7: uniqueness forces `π ∘ ψ = φ`.
  have hcomp : π.comp ψ = φ := by
    obtain ⟨χ, -, hχu⟩ := huniv B (fun x => φ (ι x)) hSfin
    have h1 : π.comp ψ = χ := by
      refine hχu _ ⟨isLocallyConstantHom_comp ψ π hψopen, ?_⟩
      intro x
      rw [MonoidHom.comp_apply, hψι x]
      exact hg1 x
    have h2 : φ = χ := hχu _ ⟨hφ, fun x => rfl⟩
    rw [h1, h2]
  -- Step 8: `ψ` is onto.
  have hsurj : Function.Surjective ψ := by
    intro a
    obtain ⟨γ, hγ⟩ := hφs (π a)
    have hπψ : π (ψ γ) = π a := by
      rw [← MonoidHom.comp_apply π ψ, hcomp, hγ]
    have hmem : a * (ψ γ)⁻¹ ∈ MonoidHom.ker π := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπψ, mul_inv_cancel]
    obtain ⟨c, hc⟩ : ∃ c : ↥(MonoidHom.ker π), (c : A) = a * (ψ γ)⁻¹ :=
      ⟨⟨_, hmem⟩, rfl⟩
    refine ⟨ι (kemb c : X) * γ, ?_⟩
    rw [map_mul, hψι, hgker c, hc]
    group
  exact ⟨ψ, hψopen, hsurj, hcomp⟩

theorem main : Hypothesis → Result := by
  intro h hnfg A B iA iB fA fB π hπ φ hφ hφs
  haveI := iA
  haveI := iB
  haveI := fA
  haveI := fB
  exact properSolution_of_isFreeProfinite h hnfg A B π hπ φ hφ hφs
