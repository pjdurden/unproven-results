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
/-- The completions of `T`: complete theories of models of `T`. -/
def Completions {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  {S | ∃ M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T, S = L.completeTheory M}

/-- A countable theory with countably many completions has at most countably many or
exactly continuum many countable models up to isomorphism. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (Completions T).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

lemma subset_of_mem_completions {L : FirstOrder.Language.{0, 0}} {T S : L.Theory}
    (hS : S ∈ Completions T) : T ⊆ S := by
  obtain ⟨M, rfl⟩ := hS
  intro φ hφ
  exact (Theory.Model.realize_of_mem φ hφ : M.Carrier ⊨ φ)

def liftModel {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (h : T ⊆ S)
    (M : CountableModel S) : CountableModel T :=
  (Subtype.mk
    ({ Carrier := M.1.Carrier, struc := M.1.struc,
       is_model := Theory.Model.mono M.1.is_model h,
       nonempty' := M.1.nonempty' } : Theory.ModelType.{0, 0, 0} T) M.2 : CountableModel T)

def liftClass {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (h : T ⊆ S) :
    CountableModelClasses S → CountableModelClasses T :=
  Quot.map (liftModel h) (by
    intro a b e
    exact e)

lemma iso_refl {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    CountableModelIsoRel T M M :=
  Nonempty.intro (FirstOrder.Language.Equiv.refl L M.1)

lemma iso_symm {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {M N : CountableModel T}
    (h : CountableModelIsoRel T M N) : CountableModelIsoRel T N M := by
  obtain ⟨e⟩ := h
  exact Nonempty.intro e.symm

lemma iso_trans {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {M N P : CountableModel T}
    (h1 : CountableModelIsoRel T M N) (h2 : CountableModelIsoRel T N P) :
    CountableModelIsoRel T M P := by
  obtain ⟨e⟩ := h1
  obtain ⟨f⟩ := h2
  exact Nonempty.intro (f.comp e)

lemma iso_of_mk_eq {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {M N : CountableModel T}
    (h : Quot.mk (CountableModelIsoRel T) M = Quot.mk (CountableModelIsoRel T) N) :
    CountableModelIsoRel T M N := by
  let P : Quot (CountableModelIsoRel T) → Prop :=
    Quot.lift (fun c => CountableModelIsoRel T M c)
      (fun c d hcd => propext ⟨fun hc => iso_trans hc hcd,
        fun hd => iso_trans hd (iso_symm hcd)⟩)
  have hP : P (Quot.mk (CountableModelIsoRel T) M) := iso_refl M
  rw [h] at hP
  exact hP

lemma liftClass_injective {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (h : T ⊆ S) :
    Function.Injective (liftClass h) := by
  intro a b hab
  obtain ⟨M, rfl⟩ := Quot.exists_rep a
  obtain ⟨N, rfl⟩ := Quot.exists_rep b
  have hab' : Quot.mk (CountableModelIsoRel T) (liftModel h M) =
      Quot.mk (CountableModelIsoRel T) (liftModel h N) := hab
  have e : CountableModelIsoRel T (liftModel h M) (liftModel h N) :=
    iso_of_mk_eq (T := T) hab'
  obtain ⟨f⟩ := e
  have e' : CountableModelIsoRel S M N := Nonempty.intro f
  exact Quot.sound e'

def toT {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    (Σ S : Completions T, CountableModelClasses S.1) → CountableModelClasses T :=
  fun p => liftClass (subset_of_mem_completions p.1.2) p.2

def ownModel {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    CountableModel (L.completeTheory M.1.Carrier) :=
  (Subtype.mk
    ({ Carrier := M.1.Carrier, struc := M.1.struc,
       is_model := ⟨fun _ hφ => hφ⟩,
       nonempty' := M.1.nonempty' } :
        Theory.ModelType.{0, 0, 0} (L.completeTheory M.1.Carrier)) M.2 :
    CountableModel (L.completeTheory M.1.Carrier))

lemma toT_surjective {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Function.Surjective (toT T) := by
  intro q
  obtain ⟨M, rfl⟩ := Quot.exists_rep q
  have hmem : L.completeTheory M.1.Carrier ∈ Completions T := ⟨M.1, rfl⟩
  exact ⟨⟨⟨L.completeTheory M.1.Carrier, hmem⟩, Quot.mk _ (ownModel M)⟩, rfl⟩

theorem main : Hypothesis → Result := by
  intro H L hL T hC
  have hCc : Cardinal.mk (Completions T) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 hC.to_subtype
  have hS : ∀ S : Completions T,
      Cardinal.mk (CountableModelClasses S.1) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses S.1) = Cardinal.continuum := by
    intro S
    apply H L S.1
    obtain ⟨M, hM⟩ := S.2
    rw [hM]
    exact FirstOrder.Language.completeTheory.isComplete L M
  have hsurj := toT_surjective T
  by_cases hall : ∀ S : Completions T,
      Cardinal.mk (CountableModelClasses S.1) ≤ Cardinal.aleph0
  · left
    have : Countable (Completions T) := hC.to_subtype
    have : ∀ S : Completions T, Countable (CountableModelClasses S.1) :=
      fun S => Cardinal.mk_le_aleph0_iff.1 (hall S)
    have : Countable (CountableModelClasses T) := hsurj.countable
    exact Cardinal.mk_le_aleph0_iff.2 inferInstance
  · right
    obtain ⟨S0, hS0⟩ := not_forall.1 hall
    have h0 : Cardinal.mk (CountableModelClasses S0.1) = Cardinal.continuum :=
      (hS S0).resolve_left hS0
    apply le_antisymm
    · refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
      rw [Cardinal.mk_sigma]
      have hle : ∀ S : Completions T,
          Cardinal.mk (CountableModelClasses S.1) ≤ Cardinal.continuum :=
        fun S => (hS S).elim (fun h => h.trans Cardinal.aleph0_le_continuum) le_of_eq
      refine (Cardinal.sum_le_sum _ _ hle).trans ?_
      rw [Cardinal.sum_const, Cardinal.lift_continuum]
      refine (mul_le_mul' (Cardinal.lift_le_aleph0.2 hCc) le_rfl).trans ?_
      rw [Cardinal.aleph0_mul_continuum]
    · rw [← h0]
      exact Cardinal.mk_le_of_injective (liftClass_injective (subset_of_mem_completions S0.2))

theorem reverse : Result → Hypothesis := by
  intro R L hL T hT
  refine R L T (Set.Finite.countable (Set.Subsingleton.finite ?_))
  rintro _ ⟨M, rfl⟩ _ ⟨N, rfl⟩
  apply Set.ext
  intro φ
  exact (hT.realize_sentence_iff φ M).trans (hT.realize_sentence_iff φ N).symm
