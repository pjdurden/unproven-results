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
/-- The complete theories of the countable models of `T`, i.e. the completions of `T`
that have a countable model (by downward Löwenheim-Skolem, all of them). -/
def realizedCompletions {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  Set.range (fun M : CountableModel T => L.completeTheory M.1)

open FirstOrder FirstOrder.Language in
/-- Vaught's dichotomy for arbitrary (possibly incomplete) theories with countably many
completions. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (realizedCompletions T).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

theorem iso_equivalence {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Equivalence (CountableModelIsoRel T) := by
  constructor
  · intro M
    exact Nonempty.intro (FirstOrder.Language.Equiv.refl L _)
  · intro M N h
    obtain ⟨f⟩ := h
    exact Nonempty.intro f.symm
  · intro M N P h₁ h₂
    obtain ⟨f⟩ := h₁
    obtain ⟨g⟩ := h₂
    exact Nonempty.intro (g.comp f)

theorem classes_mk_eq_iff {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (M N : CountableModel T) :
    (Quot.mk (CountableModelIsoRel T) M = Quot.mk (CountableModelIsoRel T) N) ↔
      CountableModelIsoRel T M N := by
  constructor
  · intro h
    exact @Quotient.exact (CountableModel T) ⟨CountableModelIsoRel T, iso_equivalence T⟩ M N h
  · intro h
    exact Quot.sound h

def liftModel {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (h : T ⊆ S)
    (M : CountableModel S) : CountableModel T :=
  Subtype.mk (M.1.subtheoryModel h) M.2

def liftClasses {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (h : T ⊆ S) :
    CountableModelClasses S → CountableModelClasses T :=
  @Quot.lift (CountableModel S) (CountableModelIsoRel S) (CountableModelClasses T)
    (fun M => Quot.mk (CountableModelIsoRel T) (liftModel h M))
    (fun _ _ r => Quot.sound r)

theorem liftClasses_injective {L : FirstOrder.Language.{0, 0}} {T S : L.Theory}
    (h : T ⊆ S) : Function.Injective (liftClasses h) := by
  intro x y hxy
  obtain ⟨M, rfl⟩ := Quot.exists_rep x
  obtain ⟨N, rfl⟩ := Quot.exists_rep y
  have h2 : CountableModelIsoRel T (liftModel h M) (liftModel h N) :=
    (classes_mk_eq_iff (liftModel h M) (liftModel h N)).1 hxy
  exact Quot.sound h2

theorem completions_subset {L : FirstOrder.Language.{0, 0}} {T S : L.Theory}
    (hS : S ∈ realizedCompletions T) : T ⊆ S := by
  obtain ⟨M, rfl⟩ := hS
  intro φ hφ
  exact M.1.is_model.realize_of_mem φ hφ

theorem completions_isComplete {L : FirstOrder.Language.{0, 0}} {T S : L.Theory}
    (hS : S ∈ realizedCompletions T) : S.IsComplete := by
  obtain ⟨M, rfl⟩ := hS
  exact FirstOrder.Language.completeTheory.isComplete L M.1

def toCompletion {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    CountableModel (L.completeTheory M.1) :=
  Subtype.mk
    { Carrier := M.1
      is_model := ⟨fun _ h => h⟩ }
    M.2

def sigmaToClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    (Σ S : realizedCompletions T, CountableModelClasses S.1) → CountableModelClasses T :=
  fun p => liftClasses (completions_subset p.1.2) p.2

theorem sigmaToClasses_surjective {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Function.Surjective (sigmaToClasses T) := by
  intro x
  obtain ⟨M, rfl⟩ := Quot.exists_rep x
  refine ⟨⟨⟨L.completeTheory M.1, Set.mem_range_self M⟩,
    Quot.mk (CountableModelIsoRel (L.completeTheory M.1)) (toCompletion M)⟩, ?_⟩
  apply Quot.sound
  exact Nonempty.intro (FirstOrder.Language.Equiv.refl L _)

theorem main : Hypothesis → Result := by
  intro hyp L _ T hC
  have hsurj := sigmaToClasses_surjective T
  have hcount : Countable (realizedCompletions T) := hC.to_subtype
  have hle : ∀ S : realizedCompletions T,
      Cardinal.mk (CountableModelClasses S.1) ≤ Cardinal.continuum := by
    intro S
    rcases hyp L S.1 (completions_isComplete S.2) with h | h
    · exact h.trans Cardinal.aleph0_le_continuum
    · exact h.le
  by_cases hall : ∀ S : realizedCompletions T, Countable (CountableModelClasses S.1)
  · left
    have hinst : ∀ S : realizedCompletions T, Countable (CountableModelClasses S.1) := hall
    have hSig : Countable (Sigma (fun S : realizedCompletions T =>
        CountableModelClasses S.1)) := inferInstance
    exact Cardinal.mk_le_aleph0_iff.2 hsurj.countable
  · right
    obtain ⟨S, hS⟩ := not_forall.1 hall
    apply le_antisymm
    · calc Cardinal.mk (CountableModelClasses T)
          ≤ Cardinal.mk (Sigma (fun S : realizedCompletions T =>
              CountableModelClasses S.1)) :=
            Cardinal.mk_le_of_surjective hsurj
        _ = Cardinal.sum
              (fun S : realizedCompletions T => Cardinal.mk (CountableModelClasses S.1)) := by
            first
              | exact Cardinal.mk_sigma _
              | simp [Cardinal.mk_sigma]
        _ ≤ Cardinal.sum (fun _ : realizedCompletions T => Cardinal.continuum.{1}) := by
            first
              | exact Cardinal.sum_le_sum _ _ hle
              | exact Cardinal.sum_le_sum hle
        _ ≤ Cardinal.aleph0 * Cardinal.continuum.{1} := by
            rw [Cardinal.sum_const]
            have h1 : Cardinal.lift.{1} (Cardinal.mk (realizedCompletions T)) ≤
                Cardinal.aleph0 :=
              Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0
            exact mul_le_mul' h1 (by simp)
        _ = Cardinal.continuum := Cardinal.aleph0_mul_continuum
    · rcases hyp L S.1 (completions_isComplete S.2) with h | h
      · exact absurd (Cardinal.mk_le_aleph0_iff.1 h) hS
      · rw [← h]
        exact Cardinal.mk_le_of_injective (liftClasses_injective (completions_subset S.2))

theorem reverse : Result → Hypothesis := by
  intro hres L _ T hT
  apply hres L T
  apply Set.Subsingleton.countable
  intro a ha b hb
  obtain ⟨M, rfl⟩ := ha
  obtain ⟨N, rfl⟩ := hb
  apply Set.ext
  intro φ
  exact (hT.realize_sentence_iff φ M.1).trans (hT.realize_sentence_iff φ N.1).symm
