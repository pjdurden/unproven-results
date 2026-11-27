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
open FirstOrder FirstOrder.Language

/-- The complete theories realized by countable models of `T`. -/
def countableCompletions {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  {S | ∃ M : CountableModel T, S = L.completeTheory M.1}

/-- Vaught's dichotomy for an arbitrary theory whose countable models realize only
countably many complete theories. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (countableCompletions T).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

theorem isoRel_equivalence {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Equivalence (CountableModelIsoRel T) := by
  refine ⟨fun M => ?_, fun {M N} h => ?_, fun {M N P} h1 h2 => ?_⟩
  · exact Nonempty.intro (FirstOrder.Language.Equiv.refl L M.1)
  · obtain ⟨e⟩ := h
    exact Nonempty.intro e.symm
  · obtain ⟨e⟩ := h1
    obtain ⟨f⟩ := h2
    exact Nonempty.intro (f.comp e)

def liftModel {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (h : T ⊆ S)
    (M : CountableModel S) : CountableModel T :=
  (⟨({ Carrier := M.1.Carrier, struc := M.1.struc,
       is_model := Theory.Model.mono M.1.is_model h,
       nonempty' := M.1.nonempty' } : Theory.ModelType.{0, 0, 0} T), M.2⟩ :
    {N : Theory.ModelType.{0, 0, 0} T // Countable N})

def classMap {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (h : T ⊆ S) :
    CountableModelClasses S → CountableModelClasses T :=
  Quot.lift (r := CountableModelIsoRel S)
    (fun M => Quot.mk (CountableModelIsoRel T) (liftModel h M))
    (fun a b hab => Quot.sound hab)

theorem classMap_injective {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (h : T ⊆ S) :
    Function.Injective (classMap h) := by
  have e := isoRel_equivalence T
  intro x y
  refine Quot.ind (r := CountableModelIsoRel S)
    (β := fun x => classMap h x = classMap h y → x = y) (fun a => ?_) x
  refine Quot.ind (r := CountableModelIsoRel S)
    (β := fun y => classMap h (Quot.mk (CountableModelIsoRel S) a) = classMap h y →
      Quot.mk (CountableModelIsoRel S) a = y) (fun b => ?_) y
  intro hab
  have hab' : Quot.mk (CountableModelIsoRel T) (liftModel h a) =
      Quot.mk (CountableModelIsoRel T) (liftModel h b) := hab
  let g : CountableModelClasses T → Prop :=
    Quot.lift (r := CountableModelIsoRel T)
      (fun N => CountableModelIsoRel T (liftModel h a) N)
      (fun N₁ N₂ hN => propext ⟨fun h1 => e.trans h1 hN, fun h2 => e.trans h2 (e.symm hN)⟩)
  have h0 : g (Quot.mk (CountableModelIsoRel T) (liftModel h a)) := by
    show CountableModelIsoRel T (liftModel h a) (liftModel h a)
    exact e.refl _
  have h1 : g (Quot.mk (CountableModelIsoRel T) (liftModel h b)) :=
    Eq.mp (congrArg g hab') h0
  have h2 : CountableModelIsoRel T (liftModel h a) (liftModel h b) := h1
  exact Quot.sound h2

theorem sub_completeTheory {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (M : CountableModel T) : T ⊆ L.completeTheory M.1 := by
  intro φ hφ
  exact FirstOrder.Language.mem_completeTheory.2 (Theory.Model.realize_of_mem φ hφ)

theorem completion_sub {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (s : countableCompletions T) : T ⊆ s.1 := by
  obtain ⟨M, hM⟩ := s.2
  rw [hM]
  exact sub_completeTheory M

theorem completion_isComplete {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (s : countableCompletions T) : (s.1 : L.Theory).IsComplete := by
  obtain ⟨M, hM⟩ := s.2
  rw [hM]
  exact completeTheory.isComplete (L := L) (M := (M.1 : Type))

def toCompletionModel {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (M : CountableModel T) : CountableModel (L.completeTheory M.1) :=
  (⟨({ Carrier := M.1.Carrier, struc := M.1.struc,
       is_model := ⟨fun φ hφ => hφ⟩, nonempty' := M.1.nonempty' } :
       Theory.ModelType.{0, 0, 0} (L.completeTheory M.1)), M.2⟩ :
    {N : Theory.ModelType.{0, 0, 0} (L.completeTheory M.1) // Countable N})

def sigmaMap {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    (Σ s : countableCompletions T, CountableModelClasses s.1) → CountableModelClasses T :=
  fun p => classMap (completion_sub p.1) p.2

theorem sigmaMap_surjective {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Function.Surjective (sigmaMap T) := by
  intro x
  refine Quot.ind (r := CountableModelIsoRel T)
    (β := fun x => ∃ p, sigmaMap T p = x) (fun M => ?_) x
  have hS : L.completeTheory M.1 ∈ countableCompletions T := ⟨M, rfl⟩
  refine ⟨⟨⟨L.completeTheory M.1, hS⟩,
    Quot.mk (CountableModelIsoRel (L.completeTheory M.1)) (toCompletionModel M)⟩, ?_⟩
  show Quot.mk (CountableModelIsoRel T)
      (liftModel (completion_sub ⟨L.completeTheory M.1, hS⟩) (toCompletionModel M)) =
    Quot.mk (CountableModelIsoRel T) M
  exact Quot.sound (Nonempty.intro (FirstOrder.Language.Equiv.refl L M.1))

theorem main : Hypothesis → Result := by
  intro hyp
  intro L _ T hR
  haveI : Countable (countableCompletions T) := hR.to_subtype
  have hs : ∀ s : countableCompletions T,
      Cardinal.mk (CountableModelClasses s.1) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses s.1) = Cardinal.continuum :=
    fun s => hyp L s.1 (completion_isComplete s)
  have hup : Cardinal.mk (CountableModelClasses T) ≤
      Cardinal.mk (Σ s : countableCompletions T, CountableModelClasses s.1) :=
    Cardinal.mk_le_of_surjective (sigmaMap_surjective T)
  by_cases hB : ∃ s : countableCompletions T,
      Cardinal.mk (CountableModelClasses s.1) = Cardinal.continuum
  · obtain ⟨s0, hs0⟩ := hB
    right
    apply le_antisymm
    · have hg : ∀ s : countableCompletions T,
          Nonempty (CountableModelClasses s.1 ↪ CountableModelClasses s0.1) := by
        intro s
        rw [← Cardinal.le_def, hs0]
        rcases hs s with h | h
        · exact h.trans Cardinal.aleph0_le_continuum
        · exact h.le
      have hF : Function.Injective
          (fun p : (Σ s : countableCompletions T, CountableModelClasses s.1) =>
            ((p.1, Classical.choice (hg p.1) p.2) :
              countableCompletions T × CountableModelClasses s0.1)) := by
        rintro ⟨s, x⟩ ⟨t, y⟩ hxy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨rfl, h2⟩ := hxy
        have h3 := (Classical.choice (hg s)).injective h2
        subst h3
        rfl
      calc Cardinal.mk (CountableModelClasses T)
          ≤ Cardinal.mk (Σ s : countableCompletions T, CountableModelClasses s.1) := hup
        _ ≤ Cardinal.mk (countableCompletions T × CountableModelClasses s0.1) :=
            Cardinal.mk_le_of_injective hF
        _ = Cardinal.lift.{1} (Cardinal.mk (countableCompletions T)) *
              Cardinal.mk (CountableModelClasses s0.1) := by
            rw [Cardinal.mk_prod, Cardinal.lift_uzero]
        _ ≤ Cardinal.aleph0 * Cardinal.continuum :=
            mul_le_mul' (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0) hs0.le
        _ = Cardinal.continuum := Cardinal.aleph0_mul_continuum
    · rw [← hs0]
      exact Cardinal.mk_le_of_injective (classMap_injective (completion_sub s0))
  · left
    push_neg at hB
    have hc : ∀ s : countableCompletions T, Countable (CountableModelClasses s.1) := by
      intro s
      rcases hs s with h | h
      · exact Cardinal.mk_le_aleph0_iff.1 h
      · exact absurd h (hB s)
    exact hup.trans Cardinal.mk_le_aleph0
