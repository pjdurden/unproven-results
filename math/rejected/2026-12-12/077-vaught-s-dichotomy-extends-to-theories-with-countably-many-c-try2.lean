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
/-- A theory in a countable language with only countably many completions has
either at most countably many or exactly continuum many countable models,
counted up to isomorphism. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    {S : L.Theory | T ⊆ S ∧ S.IsMaximal}.Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

section Aux

variable {L : FirstOrder.Language.{0, 0}}

/-- A countable model of `S` viewed as a countable model of a subtheory `T`. -/
def restrictModel {T S : L.Theory} (h : T ⊆ S) (M : CountableModel S) : CountableModel T :=
  Subtype.mk
    ({ Carrier := M.1.Carrier, struc := M.1.struc, nonempty' := M.1.nonempty',
       is_model := Theory.Model.mono M.1.is_model h } : Theory.ModelType.{0, 0, 0} T)
    M.2

/-- A countable model viewed as a model of its own complete theory. -/
def toComplete {T : L.Theory} (M : CountableModel T) :
    CountableModel (L.completeTheory M.1) :=
  Subtype.mk
    ({ Carrier := M.1.Carrier, struc := M.1.struc, nonempty' := M.1.nonempty',
       is_model := ⟨fun _φ hφ => hφ⟩ } : Theory.ModelType.{0, 0, 0} (L.completeTheory M.1))
    M.2

def restrictClass {T S : L.Theory} (h : T ⊆ S) :
    CountableModelClasses S → CountableModelClasses T :=
  Quot.lift (r := CountableModelIsoRel S) (β := CountableModelClasses T)
    (fun M => Quot.mk (CountableModelIsoRel T) (restrictModel h M))
    (by
      intro M N hMN
      apply Quot.sound
      exact hMN)

theorem iso_of_quot_eq {T : L.Theory} (M N : CountableModel T)
    (h : Quot.mk (CountableModelIsoRel T) M = Quot.mk (CountableModelIsoRel T) N) :
    Nonempty (M.1 ≃[L] N.1) := by
  have resp : ∀ a b : CountableModel T, CountableModelIsoRel T a b →
      Nonempty (M.1 ≃[L] a.1) = Nonempty (M.1 ≃[L] b.1) := by
    intro a b hab
    obtain ⟨g⟩ := hab
    apply propext
    constructor
    · rintro ⟨f⟩
      exact ⟨g.comp f⟩
    · rintro ⟨f⟩
      exact ⟨g.symm.comp f⟩
  have key : Nonempty (M.1 ≃[L] M.1) = Nonempty (M.1 ≃[L] N.1) :=
    congrArg (Quot.lift (fun K : CountableModel T => Nonempty (M.1 ≃[L] K.1)) resp) h
  have hrefl : Nonempty (M.1 ≃[L] M.1) := ⟨FirstOrder.Language.Equiv.refl L _⟩
  exact cast key hrefl

theorem restrictClass_injective {T S : L.Theory} (h : T ⊆ S) :
    Function.Injective (restrictClass h) := by
  intro x y
  refine Quot.ind (r := CountableModelIsoRel S)
    (β := fun x => restrictClass h x = restrictClass h y → x = y) ?_ x
  intro M
  refine Quot.ind (r := CountableModelIsoRel S)
    (β := fun y => restrictClass h (Quot.mk _ M) = restrictClass h y →
      Quot.mk (CountableModelIsoRel S) M = y) ?_ y
  intro N hMN
  apply Quot.sound
  exact iso_of_quot_eq (restrictModel h M) (restrictModel h N) hMN

/-- Complete, maximal extensions of `T`. -/
abbrev CompleteExt (T : L.Theory) : Type :=
  {S : L.Theory // (T ⊆ S ∧ S.IsMaximal) ∧ S.IsComplete}

def sigmaToClasses (T : L.Theory) :
    (Σ S : CompleteExt T, CountableModelClasses S.1) → CountableModelClasses T :=
  fun p => restrictClass p.1.2.1.1 p.2

theorem sigmaToClasses_surjective (T : L.Theory) :
    Function.Surjective (sigmaToClasses T) := by
  intro c
  refine Quot.ind (r := CountableModelIsoRel T)
    (β := fun c => ∃ p, sigmaToClasses T p = c) ?_ c
  intro M
  have : Nonempty M.1 := M.1.nonempty'
  have hsub : T ⊆ L.completeTheory M.1 := by
    intro φ hφ
    exact Theory.Model.realize_of_mem (M := M.1) φ hφ
  have hcomp : (L.completeTheory M.1).IsComplete := completeTheory.isComplete L M.1
  have hmax : (L.completeTheory M.1).IsMaximal := completeTheory.isMaximal L M.1
  refine ⟨⟨⟨L.completeTheory M.1, ⟨hsub, hmax⟩, hcomp⟩,
    Quot.mk (CountableModelIsoRel (L.completeTheory M.1)) (toComplete M)⟩, ?_⟩
  exact Quot.sound ⟨FirstOrder.Language.Equiv.refl L _⟩

theorem maximal_ext_unique {T : L.Theory} (hT : T.IsComplete)
    {S1 S2 : L.Theory} (h1 : T ⊆ S1 ∧ S1.IsMaximal) (h2 : T ⊆ S2 ∧ S2.IsMaximal) :
    S1 ⊆ S2 := by
  intro φ hφ
  obtain ⟨M1⟩ := h1.2.1
  obtain ⟨M2⟩ := h2.2.1
  have : (M1 : Type) ⊨ T := Theory.Model.mono inferInstance h1.1
  have : (M2 : Type) ⊨ T := Theory.Model.mono inferInstance h2.1
  have r1 : (M1 : Type) ⊨ φ := Theory.Model.realize_of_mem φ hφ
  have hTφ : T ⊨ᵇ φ := (hT.realize_sentence_iff φ (M1 : Type)).1 r1
  have r2 : (M2 : Type) ⊨ φ := (hT.realize_sentence_iff φ (M2 : Type)).2 hTφ
  rcases h2.2.2 φ with h | h
  · exact h
  · exfalso
    have h3 : (M2 : Type) ⊨ φ.not := Theory.Model.realize_of_mem _ h
    have h4 : ¬ (M2 : Type) ⊨ φ := by simpa using h3
    exact h4 r2

end Aux

theorem main : Hypothesis → Result := by
  intro hyp L _ T hA
  have hAc : Countable {S : L.Theory // T ⊆ S ∧ S.IsMaximal} := by
    first
      | exact hA.to_subtype
      | exact Set.countable_coe_iff.mpr hA
  have : Countable (CompleteExt T) :=
    Function.Injective.countable
      (f := fun p : CompleteExt T => (⟨p.1, p.2.1⟩ : {S : L.Theory // T ⊆ S ∧ S.IsMaximal}))
      (by
        intro a b hab
        have hv := congrArg (fun z : {S : L.Theory // T ⊆ S ∧ S.IsMaximal} => z.val) hab
        exact Subtype.ext hv)
  have hfib : ∀ S : CompleteExt T,
      Cardinal.mk (CountableModelClasses S.1) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses S.1) = Cardinal.continuum :=
    fun S => hyp L S.1 S.2.2
  have hsurj := sigmaToClasses_surjective T
  by_cases hall : ∀ S : CompleteExt T, Cardinal.mk (CountableModelClasses S.1) ≤ Cardinal.aleph0
  · left
    have : ∀ S : CompleteExt T, Countable (CountableModelClasses S.1) :=
      fun S => Cardinal.mk_le_aleph0_iff.mp (hall S)
    exact Cardinal.mk_le_aleph0_iff.mpr hsurj.countable
  · right
    obtain ⟨S0, hS0⟩ := not_forall.mp hall
    have hS0c : Cardinal.mk (CountableModelClasses S0.1) = Cardinal.continuum :=
      (hfib S0).resolve_left hS0
    apply le_antisymm
    · have hU : Cardinal.mk (ULift.{1} (Set ℕ)) = Cardinal.continuum := by
        first
          | rw [Cardinal.mk_uLift, Cardinal.mk_set_nat, Cardinal.lift_continuum]
          | simp [Cardinal.mk_set_nat]
      have he : ∀ S : CompleteExt T,
          ∃ f : CountableModelClasses S.1 → Set ℕ, Function.Injective f := by
        intro S
        have hle : Cardinal.mk (CountableModelClasses S.1) ≤
            Cardinal.mk (ULift.{1} (Set ℕ)) := by
          rw [hU]
          rcases hfib S with h | h
          · exact h.trans Cardinal.aleph0_le_continuum
          · exact h.le
        obtain ⟨g⟩ : Nonempty (CountableModelClasses S.1 ↪ ULift.{1} (Set ℕ)) := by
          first
            | exact (Cardinal.le_def _ _).1 hle
            | exact Cardinal.lift_mk_le'.1 (by simpa using hle)
        exact ⟨fun x => (g x).down, fun a b hab => g.injective (ULift.down_injective hab)⟩
      choose e he using he
      obtain ⟨c, hc⟩ := Countable.exists_injective_nat (CompleteExt T)
      have hG : Function.Injective
          (fun p : (Σ S : CompleteExt T, CountableModelClasses S.1) =>
            (ULift.up (c p.1, e p.1 p.2) : ULift.{1} (ℕ × Set ℕ))) := by
        rintro ⟨S, x⟩ ⟨S', x'⟩ hxy
        have h1 : c S = c S' :=
          congrArg (fun z : ULift.{1} (ℕ × Set ℕ) => z.down.1) hxy
        have h2 : e S x = e S' x' :=
          congrArg (fun z : ULift.{1} (ℕ × Set ℕ) => z.down.2) hxy
        obtain rfl := hc h1
        obtain rfl := he _ h2
        rfl
      have hprod : Cardinal.mk (ℕ × Set ℕ) = Cardinal.continuum := by
        first
          | (rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat,
              Cardinal.mk_set_nat]; exact Cardinal.aleph0_mul_continuum)
          | (simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_uzero,
              Cardinal.mk_nat, Cardinal.mk_set_nat]; exact Cardinal.aleph0_mul_continuum)
          | simp [Cardinal.mk_set_nat]
      have hUL : Cardinal.mk (ULift.{1} (ℕ × Set ℕ)) = Cardinal.continuum := by
        first
          | rw [Cardinal.mk_uLift, hprod, Cardinal.lift_continuum]
          | simp [hprod]
      exact (Cardinal.mk_le_of_surjective hsurj).trans
        ((Cardinal.mk_le_of_injective hG).trans hUL.le)
    · have hlow : Cardinal.mk (CountableModelClasses S0.1) ≤
          Cardinal.mk (CountableModelClasses T) :=
        Cardinal.mk_le_of_injective (restrictClass_injective S0.2.1.1)
      rw [hS0c] at hlow
      exact hlow

theorem reverse : Result → Hypothesis := by
  intro hR L _ T hT
  apply hR L T
  apply Set.Subsingleton.countable
  intro S1 h1 S2 h2
  exact Set.Subset.antisymm (maximal_ext_unique hT h1 h2) (maximal_ext_unique hT h2 h1)
