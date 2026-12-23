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
/-- Either `ℚ^ab` is algebraically closed (its absolute Galois group is trivial), or some
automorphism of `ℚ̄` fixing `ℚ^ab` has infinite order. -/
def Result : Prop :=
  (∀ σ : GalQAb, σ = 1) ∨ ∃ σ : GalQAb, ∀ n : ℕ, 0 < n → σ ^ n ≠ 1

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis IsFreeProfinite at h
  obtain ⟨_, hT2, _, X, ι, _, hcl, hfree⟩ := h
  haveI := hT2
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x0⟩ := hX
    right
    refine ⟨ι x0, ?_⟩
    intro n hn heq
    haveI : Finite (Multiplicative (ZMod (n+1))) :=
      inferInstanceAs (Finite (ZMod (n+1)))
    let f : X → Multiplicative (ZMod (n+1)) :=
      fun x => if x = x0 then Multiplicative.ofAdd 1 else 1
    have hf0 : f x0 = Multiplicative.ofAdd 1 := by simp [f]
    have hfin : Set.Finite {x | f x ≠ 1} := by
      apply (Set.finite_singleton x0).subset
      intro x hx
      by_contra hc
      have hx' : f x ≠ 1 := hx
      have h' : x ≠ x0 := hc
      apply hx'
      simp [f, h']
    obtain ⟨φ, ⟨_, hφ⟩, _⟩ := hfree (Multiplicative (ZMod (n+1))) f hfin
    have h1 : φ (ι x0) ^ n = 1 := by rw [← map_pow, heq, map_one]
    rw [hφ x0, hf0] at h1
    have h2 : ((n : ℕ) : ZMod (n+1)) = 0 := by
      have := congrArg Multiplicative.toAdd h1
      first
        | simpa using this
        | (change n • (1 : ZMod (n+1)) = 0 at this; simpa using this)
    have h3 := (CharP.cast_eq_zero_iff (ZMod (n+1)) (n+1) n).mp h2
    have := Nat.le_of_dvd hn h3
    omega
  · left
    intro σ
    haveI : IsEmpty X := not_nonempty_iff.mp hX
    rw [Set.range_eq_empty ι, Subgroup.closure_empty, Subgroup.coe_bot,
      closure_singleton] at hcl
    have hσ : σ ∈ ({1} : Set GalQAb) := by rw [hcl]; trivial
    exact Set.mem_singleton_iff.mp hσ
