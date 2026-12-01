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
/-- For any theory in a countable language whose countable models realize only countably
many complete theories, the number of countable models up to isomorphism is either at
most countable or at least the continuum. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (Set.range (fun M : CountableModel T => L.completeTheory M.1)).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.continuum ≤ Cardinal.mk (CountableModelClasses T)

-- @@ Proof
open FirstOrder FirstOrder.Language

theorem subset_complete {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    T ⊆ L.completeTheory M.1 := by
  intro φ hφ
  have h : (M.1 : Type) ⊨ φ := by
    first
      | exact FirstOrder.Language.Theory.realize_sentence_of_mem T hφ
      | exact FirstOrder.Language.Theory.realize_sentence_of_mem hφ
  exact h

def toComplete {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    CountableModel (L.completeTheory M.1) :=
  (⟨{ Carrier := M.1.Carrier }, M.2⟩ :
    {N : FirstOrder.Language.Theory.ModelType.{0, 0, 0} (L.completeTheory M.1) // Countable N})

def restrict {L : FirstOrder.Language.{0, 0}} {T C : L.Theory} (h : T ⊆ C)
    (N : CountableModel C) : CountableModel T :=
  (⟨N.1.subtheoryModel h, N.2⟩ :
    {M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T // Countable M})

def liftR {L : FirstOrder.Language.{0, 0}} {T C : L.Theory} (h : T ⊆ C) :
    CountableModelClasses C → CountableModelClasses T :=
  Quot.lift (r := CountableModelIsoRel C)
    (fun N : CountableModel C =>
      (Quot.mk (CountableModelIsoRel T) (restrict h N) : CountableModelClasses T))
    (fun a b hab => Quot.sound hab)

def isoTo {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (b : CountableModel T) :
    CountableModelClasses T → Prop :=
  Quot.lift (r := CountableModelIsoRel T)
    (fun M : CountableModel T => Nonempty (M.1 ≃[L] b.1))
    (fun (M N : CountableModel T) (hMN : Nonempty (M.1 ≃[L] N.1)) => by
      obtain ⟨e⟩ := hMN
      show Nonempty (M.1 ≃[L] b.1) = Nonempty (N.1 ≃[L] b.1)
      exact propext ⟨fun ⟨f⟩ => ⟨f.comp e.symm⟩, fun ⟨f⟩ => ⟨f.comp e⟩⟩)

theorem liftR_injective {L : FirstOrder.Language.{0, 0}} {T C : L.Theory} (h : T ⊆ C) :
    Function.Injective (liftR h) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Quot.exists_rep (r := CountableModelIsoRel C) x
  obtain ⟨b, rfl⟩ := Quot.exists_rep (r := CountableModelIsoRel C) y
  have key : isoTo (restrict h b) (liftR h (Quot.mk (CountableModelIsoRel C) a)) =
      isoTo (restrict h b) (liftR h (Quot.mk (CountableModelIsoRel C) b)) :=
    congrArg (isoTo (restrict h b)) hxy
  have hb : isoTo (restrict h b) (liftR h (Quot.mk (CountableModelIsoRel C) b)) := by
    show Nonempty ((restrict h b).1 ≃[L] (restrict h b).1)
    first
      | exact ⟨FirstOrder.Language.Equiv.refl L _⟩
      | exact ⟨FirstOrder.Language.Equiv.refl _ _⟩
  have ha : Nonempty ((restrict h a).1 ≃[L] (restrict h b).1) := Eq.mpr key hb
  apply Quot.sound
  exact ha

abbrev rangeSet {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  Set.range (fun M : CountableModel T => L.completeTheory M.1)

theorem sub_of_mem {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (i : rangeSet T) :
    T ⊆ i.1 := by
  have hmem : ∃ M : CountableModel T, L.completeTheory M.1 = i.1 := i.2
  obtain ⟨M, hM⟩ := hmem
  rw [← hM]
  exact subset_complete M

def gather {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    (Σ i : rangeSet T, CountableModelClasses i.1) → CountableModelClasses T :=
  fun p => liftR (sub_of_mem p.1) p.2

theorem gather_surjective {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Function.Surjective (gather T) := by
  intro q
  obtain ⟨M, rfl⟩ := Quot.exists_rep (r := CountableModelIsoRel T) q
  refine ⟨⟨⟨L.completeTheory M.1,
      (⟨M, rfl⟩ : ∃ N : CountableModel T, L.completeTheory N.1 = L.completeTheory M.1)⟩,
    Quot.mk (CountableModelIsoRel _) (toComplete M)⟩, ?_⟩
  first
    | exact Quot.sound (r := CountableModelIsoRel T)
        (Nonempty.intro (FirstOrder.Language.Equiv.refl L _))
    | exact Quot.sound (r := CountableModelIsoRel T)
        (Nonempty.intro (FirstOrder.Language.Equiv.refl _ _))
    | rfl

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro L _ T hS
  haveI : Countable (rangeSet T) := hS.to_subtype
  by_cases hall : ∀ i : rangeSet T, Cardinal.mk (CountableModelClasses i.1) ≤ Cardinal.aleph0
  · left
    haveI : ∀ i : rangeSet T, Countable (CountableModelClasses i.1) :=
      fun i => Cardinal.mk_le_aleph0_iff.mp (hall i)
    haveI : Countable (Σ i : rangeSet T, CountableModelClasses i.1) := inferInstance
    haveI : Countable (CountableModelClasses T) := (gather_surjective T).countable
    exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
  · right
    push_neg at hall
    obtain ⟨i, hi⟩ := hall
    have hc : (i.1 : L.Theory).IsComplete := by
      have hmem : ∃ M : CountableModel T, L.completeTheory M.1 = i.1 := i.2
      obtain ⟨M, hM⟩ := hmem
      rw [← hM]
      first
        | exact FirstOrder.Language.completeTheory.isComplete L _
        | exact FirstOrder.Language.completeTheory.isComplete _ _
        | exact FirstOrder.Language.completeTheory.isComplete
    rcases hyp L i.1 hc with h | h
    · exact absurd h (not_le.mpr hi)
    · rw [← h]
      exact Cardinal.mk_le_of_injective (liftR_injective (sub_of_mem i))
