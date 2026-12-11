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
/-- Vaught's dichotomy for a possibly incomplete theory whose countable models are
covered by countably many complete extensions. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (S : ℕ → L.Theory),
    (∀ n, (S n).IsComplete) → (∀ n, T ⊆ S n) →
    (∀ M : CountableModel T, ∃ n, (M.1 : Type) ⊨ S n) →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

theorem isoRel_equivalence {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Equivalence (CountableModelIsoRel T) := by
  constructor
  · intro M
    exact Nonempty.intro (FirstOrder.Language.Equiv.refl L M.1)
  · intro M N h
    unfold CountableModelIsoRel at h ⊢
    obtain ⟨e⟩ := h
    exact Nonempty.intro e.symm
  · intro M N P h1 h2
    unfold CountableModelIsoRel at h1 h2 ⊢
    obtain ⟨e⟩ := h1
    obtain ⟨f⟩ := h2
    exact Nonempty.intro (f.comp e)

def toT {L : FirstOrder.Language.{0, 0}} {T T' : L.Theory} (h : T ⊆ T')
    (M : CountableModel T') : CountableModel T :=
  ⟨M.1.subtheoryModel h, M.2⟩

def ofModel {L : FirstOrder.Language.{0, 0}} {T T' : L.Theory} (M : CountableModel T)
    (hM : (M.1 : Type) ⊨ T') : CountableModel T' :=
  haveI : (M.1 : Type) ⊨ T' := hM
  ⟨Theory.ModelType.of T' M.1, M.2⟩

def push {L : FirstOrder.Language.{0, 0}} {T T' : L.Theory} (h : T ⊆ T') :
    CountableModelClasses T' → CountableModelClasses T :=
  Quot.lift (fun M => Quot.mk (CountableModelIsoRel T) (toT h M))
    (by
      intro a b hab
      exact Quot.sound hab)

theorem push_injective {L : FirstOrder.Language.{0, 0}} {T T' : L.Theory} (h : T ⊆ T') :
    Function.Injective (push h) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  have h2 : Quot.mk (CountableModelIsoRel T) (toT h a)
      = Quot.mk (CountableModelIsoRel T) (toT h b) := hxy
  letI s : Setoid (CountableModel T) := ⟨CountableModelIsoRel T, isoRel_equivalence T⟩
  have h3 : Quotient.mk s (toT h a) = Quotient.mk s (toT h b) := h2
  have h4 : CountableModelIsoRel T (toT h a) (toT h b) := Quotient.exact h3
  exact Quot.sound h4

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro L _ T S hS hsub hcov
  have hdich : ∀ n, Cardinal.mk (CountableModelClasses (S n)) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses (S n)) = Cardinal.continuum :=
    fun n => hyp L (S n) (hS n)
  let F : (Σ n : ℕ, CountableModelClasses (S n)) → CountableModelClasses T :=
    fun p => push (hsub p.1) p.2
  have hF : Function.Surjective F := by
    intro q
    obtain ⟨N, rfl⟩ := Quot.exists_rep q
    obtain ⟨n, hn⟩ := hcov N
    exact ⟨⟨n, Quot.mk _ (ofModel N hn)⟩, rfl⟩
  by_cases hall : ∀ n, Cardinal.mk (CountableModelClasses (S n)) ≤ Cardinal.aleph0
  · left
    haveI : ∀ n, Countable (CountableModelClasses (S n)) :=
      fun n => Cardinal.mk_le_aleph0_iff.mp (hall n)
    haveI : Countable (CountableModelClasses T) := hF.countable
    exact Cardinal.mk_le_aleph0_iff.mpr this
  · right
    obtain ⟨n0, hn0⟩ := not_forall.mp hall
    have hc : Cardinal.mk (CountableModelClasses (S n0)) = Cardinal.continuum :=
      (hdich n0).resolve_left hn0
    apply le_antisymm
    · calc Cardinal.mk (CountableModelClasses T)
          ≤ Cardinal.mk (Σ n : ℕ, CountableModelClasses (S n)) :=
            Cardinal.mk_le_of_surjective hF
        _ = Cardinal.sum (fun n => Cardinal.mk (CountableModelClasses (S n))) :=
            Cardinal.mk_sigma _
        _ ≤ Cardinal.sum (fun _ : ℕ => Cardinal.continuum.{1}) :=
            Cardinal.sum_le_sum _ _ (fun n => (hdich n).elim
              (fun h => h.trans Cardinal.aleph0_le_continuum) le_of_eq)
        _ = Cardinal.continuum := by
            rw [Cardinal.sum_const]
            simp [Cardinal.mk_nat, Cardinal.aleph0_mul_continuum]
    · rw [← hc]
      exact Cardinal.mk_le_of_injective (push_injective (hsub n0))

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result at hR
  unfold Hypothesis
  intro L _ T hT
  exact hR L T (fun _ => T) (fun _ => hT) (fun _ => Set.Subset.rfl)
    (fun M => ⟨0, M.1.is_model⟩)
