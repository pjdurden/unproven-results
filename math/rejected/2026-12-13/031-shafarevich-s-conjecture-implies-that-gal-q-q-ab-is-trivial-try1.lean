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
/-- Either the absolute Galois group of `ℚ^ab` is trivial, or for every `n ≥ 1` it admits a
continuous (for the discrete topology on the target) surjective homomorphism onto the cyclic
group of order `n`; equivalently, `ℚ^ab` is algebraically closed or has cyclic extensions of
every degree. -/
def Result : Prop :=
  (∀ g : GalQAb, g = 1) ∨
    ∀ n : ℕ, 0 < n → ∃ φ : GalQAb →* Multiplicative (ZMod n),
      (∀ h : Multiplicative (ZMod n), IsOpen ((φ : GalQAb → Multiplicative (ZMod n)) ⁻¹' {h})) ∧
      Function.Surjective φ

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis IsFreeProfinite at h
  obtain ⟨_, ht2, _, X, ι, _, hdense, huniv⟩ := h
  haveI := ht2
  classical
  by_cases hX : Nonempty X
  · right
    obtain ⟨x0⟩ := hX
    intro n hn
    haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    haveI : Finite (Multiplicative (ZMod n)) := Finite.of_equiv _ Multiplicative.ofAdd
    obtain ⟨φ, ⟨hφo, hφι⟩, _⟩ := huniv (Multiplicative (ZMod n))
      (fun x => if x = x0 then Multiplicative.ofAdd (1 : ZMod n) else 1) (by
        apply (Set.finite_singleton x0).subset
        intro x hx
        by_contra hne
        exact hx (if_neg hne))
    refine ⟨φ, hφo, ?_⟩
    have h0 : φ (ι x0) = Multiplicative.ofAdd (1 : ZMod n) := by
      rw [hφι x0]
      simp
    intro y
    refine ⟨ι x0 ^ (Multiplicative.toAdd y).val, ?_⟩
    rw [map_pow, h0, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  · left
    haveI : IsEmpty X := not_nonempty_iff.mp hX
    rw [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.coe_bot, closure_singleton] at hdense
    intro g
    have hg := Set.mem_univ g
    rw [← hdense] at hg
    exact hg
