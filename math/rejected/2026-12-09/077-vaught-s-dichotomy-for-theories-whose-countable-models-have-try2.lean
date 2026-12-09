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
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (Set.range (fun M : CountableModel T => L.completeTheory M.1)).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

theorem rel_equivalence {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Equivalence (CountableModelIsoRel T) :=
  ⟨fun M => Nonempty.intro (FirstOrder.Language.Equiv.refl (L := L) (M := M.1)),
   fun h => Nonempty.elim h fun e => Nonempty.intro e.symm,
   fun h1 h2 => Nonempty.elim h1 fun e => Nonempty.elim h2 fun f => Nonempty.intro (f.comp e)⟩

theorem mk_eq_iff {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M N : CountableModel T) :
    (Quot.mk (CountableModelIsoRel T) M : CountableModelClasses T) =
        Quot.mk (CountableModelIsoRel T) N ↔
      CountableModelIsoRel T M N := by
  constructor
  · intro h
    let s : Setoid (CountableModel T) := ⟨CountableModelIsoRel T, rel_equivalence T⟩
    exact Quotient.exact (s := s) h
  · intro h
    exact Quot.sound h

def toT {L : FirstOrder.Language.{0, 0}} {T C : L.Theory} (h : T ⊆ C) (M : CountableModel C) :
    CountableModel T :=
  let N : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T :=
    { Carrier := M.1.Carrier
      struc := M.1.struc
      is_model := ⟨fun φ hφ => M.1.is_model.1 φ (h hφ)⟩
      nonempty' := M.1.nonempty' }
  (⟨N, M.2⟩ : {M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T // Countable M})

def toC {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    CountableModel (L.completeTheory M.1) :=
  let N : FirstOrder.Language.Theory.ModelType.{0, 0, 0} (L.completeTheory M.1) :=
    { Carrier := M.1.Carrier
      struc := M.1.struc
      is_model := ⟨fun _ hφ => hφ⟩
      nonempty' := M.1.nonempty' }
  (⟨N, M.2⟩ :
    {M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} (L.completeTheory M.1) // Countable M})

def liftT {L : FirstOrder.Language.{0, 0}} {T C : L.Theory} (h : T ⊆ C) :
    CountableModelClasses C → CountableModelClasses T :=
  Quot.lift (fun M => Quot.mk (CountableModelIsoRel T) (toT h M))
    (fun _ _ hab => Quot.sound hab)

theorem liftT_injective {L : FirstOrder.Language.{0, 0}} {T C : L.Theory} (h : T ⊆ C) :
    Function.Injective (liftT h) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  exact Quot.sound ((mk_eq_iff (toT h a) (toT h b)).1 hxy)

def thys {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  Set.range (fun M : CountableModel T => L.completeTheory M.1)

theorem subset_of_mem {L : FirstOrder.Language.{0, 0}} {T C : L.Theory}
    (hC : C ∈ thys T) : T ⊆ C := by
  obtain ⟨M, rfl⟩ := hC
  intro φ hφ
  exact M.1.is_model.1 φ hφ

theorem complete_of_mem {L : FirstOrder.Language.{0, 0}} {T C : L.Theory}
    (hC : C ∈ thys T) : C.IsComplete := by
  obtain ⟨M, rfl⟩ := hC
  exact FirstOrder.Language.completeTheory.isComplete (L := L) (M := M.1)

def sigmaMap {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    (Σ C : ULift.{1} (thys T), CountableModelClasses C.down.1) → CountableModelClasses T :=
  fun p => liftT (subset_of_mem p.1.down.2) p.2

theorem sigmaMap_surjective {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Function.Surjective (sigmaMap T) := by
  intro x
  refine ⟨⟨ULift.up ⟨L.completeTheory (Quot.out x).1,
    Set.mem_range_self (f := fun M : CountableModel T => L.completeTheory M.1) (Quot.out x)⟩,
    Quot.mk (CountableModelIsoRel _) (toC (Quot.out x))⟩, ?_⟩
  exact Quot.out_eq x

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro L _ T hS
  have hS' : (thys T).Countable := hS
  haveI : Countable (thys T) := hS'.to_subtype
  have hP : ∀ D : thys T, Cardinal.mk (CountableModelClasses D.1) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses D.1) = Cardinal.continuum :=
    fun D => hyp L D.1 (complete_of_mem D.2)
  by_cases hall : ∀ D : thys T, Cardinal.mk (CountableModelClasses D.1) ≤ Cardinal.aleph0
  · haveI : ∀ D : thys T, Countable (CountableModelClasses D.1) :=
      fun D => Cardinal.mk_le_aleph0_iff.1 (hall D)
    left
    exact Cardinal.mk_le_aleph0_iff.2 (sigmaMap_surjective T).countable
  · right
    push_neg at hall
    obtain ⟨C, hC⟩ := hall
    have hCc : Cardinal.mk (CountableModelClasses C.1) = Cardinal.continuum :=
      (hP C).resolve_left (not_le.2 hC)
    have hle : ∀ D : ULift.{1} (thys T),
        Cardinal.mk (CountableModelClasses D.down.1) ≤ Cardinal.continuum.{1} :=
      fun D => (hP D.down).elim (fun h => h.trans Cardinal.aleph0_le_continuum) le_of_eq
    apply le_antisymm
    · calc Cardinal.mk (CountableModelClasses T)
          ≤ Cardinal.mk (Σ D : ULift.{1} (thys T), CountableModelClasses D.down.1) :=
            Cardinal.mk_le_of_surjective (sigmaMap_surjective T)
        _ = Cardinal.sum (fun D : ULift.{1} (thys T) =>
              Cardinal.mk (CountableModelClasses D.down.1)) :=
            Cardinal.mk_sigma _
        _ ≤ Cardinal.sum (fun _ : ULift.{1} (thys T) => Cardinal.continuum.{1}) :=
            Cardinal.sum_le_sum _ _ hle
        _ = Cardinal.mk (ULift.{1} (thys T)) * Cardinal.continuum.{1} :=
            Cardinal.sum_const' _ _
        _ ≤ Cardinal.aleph0 * Cardinal.continuum.{1} :=
            mul_le_mul' Cardinal.mk_le_aleph0 le_rfl
        _ = Cardinal.continuum := Cardinal.aleph0_mul_continuum
    · rw [← hCc]
      exact Cardinal.mk_le_of_injective (liftT_injective (subset_of_mem C.2))

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Hypothesis
  intro L _ T hT
  apply hR L T
  refine Set.Subsingleton.countable ?_
  intro A hA B hB
  obtain ⟨M, rfl⟩ := hA
  obtain ⟨N, rfl⟩ := hB
  apply Set.ext
  intro φ
  exact (hT.realize_sentence_iff φ M.1).trans (hT.realize_sentence_iff φ N.1).symm
