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
/-- `A` is a Galois group over `ℚ^ab`: a continuous (open-fibred) surjection from
`Gal(ℚ̄/ℚ^ab)` onto `A`. -/
def IsGaloisGroupOverQAb (A : Type) [Group A] : Prop :=
  ∃ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) ∧ Function.Surjective φ

/-- `H` needs no more generators than `A`. -/
def NeedsNoMoreGenerators (H A : Type) [Group H] [Group A] : Prop :=
  ∀ (k : ℕ) (s : Fin k → A), Subgroup.closure (Set.range s) = ⊤ →
    ∃ t : Fin k → H, Subgroup.closure (Set.range t) = ⊤

def Result : Prop :=
  ∀ (A H : Type) [Group A] [Finite A] [Group H] [Finite H],
    NeedsNoMoreGenerators H A → IsGaloisGroupOverQAb A → IsGaloisGroupOverQAb H

-- @@ Proof
lemma image_le {G : Type} [Group G] [TopologicalSpace G] {X : Type} (ι : X → G)
    (hcl : closure ((Subgroup.closure (Set.range ι) : Subgroup G) : Set G) = Set.univ)
    {A : Type} [Group A] (φ : G →* A) (hφ : ∀ a, IsOpen ((φ : G → A) ⁻¹' {a})) (g : G) :
    φ g ∈ Subgroup.closure (Set.range (fun x => φ (ι x))) := by
  have hopen : ∀ S : Set A, IsOpen ((φ : G → A) ⁻¹' S) := by
    intro S
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨(φ : G → A) ⁻¹' {φ y}, ?_, hφ _, Set.mem_preimage.mpr (Set.mem_singleton _)⟩
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
    rw [hz]
    exact hy
  have hclosed : IsClosed ((φ : G → A) ⁻¹'
      ((Subgroup.closure (Set.range (fun x => φ (ι x))) : Subgroup A) : Set A)) := by
    rw [← isOpen_compl_iff, ← Set.preimage_compl]
    exact hopen _
  have hle0 : Subgroup.closure (Set.range ι) ≤
      (Subgroup.closure (Set.range (fun x => φ (ι x)))).comap φ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact Subgroup.mem_comap.mpr (Subgroup.subset_closure ⟨x, rfl⟩)
  have hle : ((Subgroup.closure (Set.range ι) : Subgroup G) : Set G) ⊆ (φ : G → A) ⁻¹'
      ((Subgroup.closure (Set.range (fun x => φ (ι x))) : Subgroup A) : Set A) := by
    intro y hy
    exact hle0 hy
  have hg : g ∈ closure ((Subgroup.closure (Set.range ι) : Subgroup G) : Set G) := by
    rw [hcl]; trivial
  exact closure_minimal hle hclosed hg

theorem transfer {G : Type} [Group G] [TopologicalSpace G] (hG : IsFreeProfinite G)
    (A H : Type) [Group A] [Finite A] [Group H] [Finite H]
    (hgen : NeedsNoMoreGenerators H A) (φ : G →* A)
    (hφo : ∀ a, IsOpen ((φ : G → A) ⁻¹' {a})) (hφs : Function.Surjective φ) :
    ∃ ψ : G →* H, (∀ h, IsOpen ((ψ : G → H) ⁻¹' {h})) ∧ Function.Surjective ψ := by
  classical
  unfold IsFreeProfinite at hG
  obtain ⟨_, _, _, X, ι, hconv, hcl, huniv⟩ := hG
  have hker : ((φ.ker : Subgroup G) : Set G) = (φ : G → A) ⁻¹' {1} := by
    ext y; simp [MonoidHom.mem_ker]
  have hS : Set.Finite {x | φ (ι x) ≠ 1} := by
    have := hconv φ.ker (by rw [hker]; exact hφo 1)
    simpa [MonoidHom.mem_ker] using this
  let S : Finset X := hS.toFinset
  have hmem : ∀ x, x ∈ S ↔ φ (ι x) ≠ 1 := fun x => hS.mem_toFinset
  let e := S.equivFin
  let s : Fin S.card → A := fun i => φ (ι (e.symm i))
  have hs : Subgroup.closure (Set.range s) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨g, rfl⟩ := hφs a
    have hg := image_le ι hcl φ hφo g
    have hle : Subgroup.closure (Set.range (fun x => φ (ι x))) ≤
        Subgroup.closure (Set.range s) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      by_cases hx : φ (ι x) = 1
      · show φ (ι x) ∈ _
        rw [hx]
        exact one_mem _
      · apply Subgroup.subset_closure
        have hxS : x ∈ S := (hmem x).mpr hx
        exact ⟨e ⟨x, hxS⟩, by simp [s]⟩
    exact hle hg
  obtain ⟨t, ht⟩ := hgen _ s hs
  let f : X → H := fun x => if hx : x ∈ S then t (e ⟨x, hx⟩) else 1
  have hf : Set.Finite {x | f x ≠ 1} := by
    apply hS.subset
    intro x hx
    by_contra hn
    apply hx
    have hnS : x ∉ S := by
      intro h'
      exact hn ((hmem x).mp h')
    simp [f, hnS]
  obtain ⟨ψ, ⟨hψo, hψι⟩, _⟩ := huniv H f hf
  refine ⟨ψ, hψo, ?_⟩
  intro h
  have hh : h ∈ Subgroup.closure (Set.range t) := by rw [ht]; trivial
  have hle : Subgroup.closure (Set.range t) ≤ ψ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine MonoidHom.mem_range.mpr ⟨ι (e.symm i), ?_⟩
    rw [hψι]
    show f (e.symm i : X) = t i
    simp only [f]
    rw [dif_pos (e.symm i).2]
    simp
  exact MonoidHom.mem_range.mp (hle hh)

theorem main : Hypothesis → Result := by
  intro hyp A H _ _ _ _ hgen hA
  obtain ⟨φ, hφo, hφs⟩ := hA
  exact transfer hyp A H hgen φ hφo hφs
