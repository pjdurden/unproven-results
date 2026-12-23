-- @@ Hyp
open FirstOrder FirstOrder.Language in
/-- Countable models (carrier in `Type 0`) of a theory `T`. -/
def CountableModel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  {M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T // Countable M}

open FirstOrder FirstOrder.Language in
/-- Isomorphism of countable models, as L-structures. -/
def CountableModelIsoRel {L : FirstOrder.Language.{0, 0}} (T : L.Theory)
    (M N : CountableModel T) : Prop :=
  Nonempty (M.1 ≃[L] N.1)

/-- Isomorphism classes of countable models of `T`. (`Quot` of an equivalence
relation is the usual quotient.) -/
def CountableModelClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  Quot (CountableModelIsoRel T)

/-- Vaught's conjecture: a complete first-order theory in a countable language has
either at most countably many or exactly continuum many countable models, counted
up to isomorphism. -/
def Hypothesis : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Stmt
open FirstOrder FirstOrder.Language in
/-- For any sequence of complete theories in countable languages, the total number of
isomorphism classes of countable models (summed over the sequence) is either at most
countable or exactly the continuum. -/
def Result : Prop :=
  ∀ (L : ℕ → FirstOrder.Language.{0, 0}) [∀ n, Countable (L n).Symbols]
    (T : ∀ n, (L n).Theory), (∀ n, (T n).IsComplete) →
      Cardinal.mk (Σ n, CountableModelClasses (T n)) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (Σ n, CountableModelClasses (T n)) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language in
theorem main : Hypothesis → Result := by
  intro h L hL T hT
  unfold Hypothesis at h
  have hk : ∀ n, Cardinal.mk (CountableModelClasses (T n)) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses (T n)) = Cardinal.continuum :=
    fun n => @h (L n) (hL n) (T n) (hT n)
  by_cases hall : ∀ n, Cardinal.mk (CountableModelClasses (T n)) ≤ Cardinal.aleph0
  · left
    have hc : ∀ n, Countable (CountableModelClasses (T n)) :=
      fun n => Cardinal.mk_le_aleph0_iff.mp (hall n)
    exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
  · right
    push_neg at hall
    obtain ⟨n, hn⟩ := hall
    have hc : Cardinal.mk (CountableModelClasses (T n)) = Cardinal.continuum :=
      (hk n).resolve_left (not_le.mpr hn)
    apply le_antisymm
    · have hle : ∀ m, Cardinal.mk (CountableModelClasses (T m)) ≤
          Cardinal.mk (Cardinal.continuum.{1}).out := by
        intro m
        rw [Cardinal.mk_out]
        rcases hk m with h1 | h1
        · exact h1.trans Cardinal.aleph0_le_continuum
        · exact h1.le
      have e : ∀ m, CountableModelClasses (T m) ↪ (Cardinal.continuum.{1}).out :=
        fun m => Classical.choice ((Cardinal.le_def _ _).mp (hle m))
      have hinj : Function.Injective
          (fun p : (Σ m, CountableModelClasses (T m)) => (p.1, e p.1 p.2)) := by
        rintro ⟨a, x⟩ ⟨b, y⟩ hxy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨rfl, h2⟩ := hxy
        rw [(e a).injective h2]
      calc Cardinal.mk (Σ m, CountableModelClasses (T m))
          ≤ Cardinal.mk (ℕ × (Cardinal.continuum.{1}).out) :=
            Cardinal.mk_le_of_injective hinj
        _ = Cardinal.aleph0 * Cardinal.continuum := by
            rw [Cardinal.mk_prod, Cardinal.mk_out, Cardinal.mk_nat]
            simp
        _ ≤ max Cardinal.aleph0 Cardinal.continuum :=
            Cardinal.mul_le_max_of_aleph0_le_left le_rfl
        _ = Cardinal.continuum := max_eq_right Cardinal.aleph0_le_continuum
    · rw [← hc]
      exact Cardinal.mk_le_of_injective
        (sigma_mk_injective (β := fun m => CountableModelClasses (T m)) (i := n))
