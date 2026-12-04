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
/-- For any theory `T` (not necessarily complete) in a countable language whose countable
models satisfy only countably many distinct complete theories, the countable models of `T`
up to isomorphism number at most `ℵ₀` or exactly `𝔠`. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (Set.range (fun M : CountableModel T => L.completeTheory M.1)).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

theorem isoRel_refl {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (M : CountableModel T) :
    CountableModelIsoRel T M M := by
  unfold CountableModelIsoRel
  first
    | exact ⟨FirstOrder.Language.Equiv.refl L _⟩
    | exact ⟨FirstOrder.Language.Equiv.refl _ _⟩
    | exact ⟨FirstOrder.Language.Equiv.refl⟩

theorem isoRel_symm {L : FirstOrder.Language.{0, 0}} (T : L.Theory) {M N : CountableModel T}
    (h : CountableModelIsoRel T M N) : CountableModelIsoRel T N M := by
  unfold CountableModelIsoRel at h ⊢
  obtain ⟨f⟩ := h
  exact ⟨f.symm⟩

theorem isoRel_trans {L : FirstOrder.Language.{0, 0}} (T : L.Theory) {M N K : CountableModel T}
    (h1 : CountableModelIsoRel T M N) (h2 : CountableModelIsoRel T N K) :
    CountableModelIsoRel T M K := by
  unfold CountableModelIsoRel at h1 h2 ⊢
  obtain ⟨f⟩ := h1
  obtain ⟨g⟩ := h2
  first
    | exact ⟨g.comp f⟩
    | exact ⟨f.trans g⟩

theorem classes_ind {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    {P : CountableModelClasses T → Prop}
    (h : ∀ M : CountableModel T, P (Quot.mk (CountableModelIsoRel T) M))
    (q : CountableModelClasses T) : P q :=
  Quot.ind h q

theorem isoRel_of_eq {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {M N : CountableModel T}
    (h : (Quot.mk (CountableModelIsoRel T) M : CountableModelClasses T) =
      Quot.mk (CountableModelIsoRel T) N) :
    CountableModelIsoRel T M N := by
  let P : CountableModelClasses T → Prop :=
    Quot.lift (fun X => CountableModelIsoRel T M X)
      (fun X Y hXY => propext ⟨fun hX => isoRel_trans T hX hXY,
        fun hY => isoRel_trans T hY (isoRel_symm T hXY)⟩)
  have hM : P (Quot.mk (CountableModelIsoRel T) M) := isoRel_refl T M
  have hN : P (Quot.mk (CountableModelIsoRel T) N) := by
    first
      | exact h ▸ hM
      | (rw [← h]; exact hM)
  exact hN

/-- The complete theory of a countable model. -/
def ctheory {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (M : CountableModel T) :
    L.Theory :=
  L.completeTheory M.1

/-- The complete theories realized by countable models of `T`. -/
abbrev Idx {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type :=
  ↥(Set.range (ctheory T))

theorem subset_of_idx {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (i : Idx T) :
    T ⊆ i.1 := by
  obtain ⟨_, M, rfl⟩ := i
  intro φ hφ
  show (M.1 : Type) ⊨ φ
  first
    | exact Theory.realize_sentence_of_mem T hφ
    | exact Theory.realize_sentence_of_mem hφ
    | exact Theory.Model.realize_of_mem φ hφ

theorem idx_complete {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (i : Idx T) :
    FirstOrder.Language.Theory.IsComplete (i.1 : L.Theory) := by
  obtain ⟨_, M, rfl⟩ := i
  first
    | exact completeTheory.isComplete L (M.1 : Type)
    | exact completeTheory.isComplete (L := L) (M := (M.1 : Type))
    | exact completeTheory.isComplete _ _

/-- A countable model of a larger theory, viewed as a countable model of `T`. -/
def liftModel {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (hTS : T ⊆ S)
    (N : CountableModel S) : CountableModel T := by
  haveI : (N.1 : Type) ⊨ T := by
    first
      | exact ⟨fun φ hφ => Theory.realize_sentence_of_mem S (hTS hφ)⟩
      | exact ⟨fun φ hφ => Theory.realize_sentence_of_mem (hTS hφ)⟩
      | exact ⟨fun φ hφ => Theory.Model.realize_of_mem φ (hTS hφ)⟩
  first
    | exact Subtype.mk (Theory.ModelType.of (T := T) (M := (N.1 : Type))) N.2
    | exact Subtype.mk (Theory.ModelType.of T (N.1 : Type)) N.2
    | exact Subtype.mk (Theory.ModelType.of (N.1 : Type)) N.2

/-- A countable model of `T`, viewed as a countable model of its complete theory. -/
def toComplete {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    CountableModel (ctheory T M) := by
  haveI : (M.1 : Type) ⊨ ctheory T M := by
    first
      | exact ⟨fun φ hφ => hφ⟩
      | exact (Theory.model_iff _).2 fun φ hφ => hφ
  first
    | exact Subtype.mk (Theory.ModelType.of (T := ctheory T M) (M := (M.1 : Type))) M.2
    | exact Subtype.mk (Theory.ModelType.of (ctheory T M) (M.1 : Type)) M.2
    | exact Subtype.mk (Theory.ModelType.of (M.1 : Type)) M.2

theorem liftModel_rel {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (hTS : T ⊆ S)
    {a b : CountableModel S} (h : CountableModelIsoRel S a b) :
    CountableModelIsoRel T (liftModel hTS a) (liftModel hTS b) := by
  unfold CountableModelIsoRel at h ⊢
  exact h

/-- Isomorphism classes of a larger theory map into those of `T`. -/
def liftClass {L : FirstOrder.Language.{0, 0}} {T S : L.Theory} (hTS : T ⊆ S) :
    CountableModelClasses S → CountableModelClasses T :=
  Quot.lift
    (fun a => (Quot.mk (CountableModelIsoRel T) (liftModel hTS a) : CountableModelClasses T))
    (fun _ _ hab => Quot.sound (liftModel_rel hTS hab))

theorem liftClass_injective {L : FirstOrder.Language.{0, 0}} {T S : L.Theory}
    (hTS : T ⊆ S) : Function.Injective (liftClass hTS) := by
  intro x y
  induction x using classes_ind with
  | h a =>
    induction y using classes_ind with
    | h b =>
      intro hxy
      have hr : CountableModelIsoRel T (liftModel hTS a) (liftModel hTS b) :=
        isoRel_of_eq hxy
      apply Quot.sound
      unfold CountableModelIsoRel at hr ⊢
      exact hr

def sigmaToClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory)
    (p : Σ i : Idx T, CountableModelClasses (i.1 : L.Theory)) : CountableModelClasses T :=
  liftClass (subset_of_idx p.1) p.2

theorem lift_toComplete_rel {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (M : CountableModel T) (h : T ⊆ ctheory T M) :
    CountableModelIsoRel T (liftModel h (toComplete M)) M := by
  unfold CountableModelIsoRel
  first
    | exact ⟨FirstOrder.Language.Equiv.refl L _⟩
    | exact ⟨FirstOrder.Language.Equiv.refl L (M.1 : Type)⟩
    | exact ⟨FirstOrder.Language.Equiv.refl _ _⟩
    | exact ⟨FirstOrder.Language.Equiv.refl⟩

theorem sigmaToClasses_surj {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Function.Surjective (sigmaToClasses T) := by
  intro q
  induction q using classes_ind with
  | h M =>
    refine ⟨⟨⟨ctheory T M, Set.mem_range_self M⟩,
      Quot.mk (CountableModelIsoRel (ctheory T M)) (toComplete M)⟩, ?_⟩
    exact Quot.sound (lift_toComplete_rel M (subset_of_idx ⟨ctheory T M, Set.mem_range_self M⟩))

theorem sigma_le_continuum {ι : Type} [Countable ι] (X : ι → Type 1)
    (h : ∀ i, Cardinal.mk (X i) ≤ Cardinal.continuum) :
    Cardinal.mk (Σ i, X i) ≤ Cardinal.continuum := by
  rw [Cardinal.mk_sigma]
  calc Cardinal.sum (fun i => Cardinal.mk (X i))
        ≤ Cardinal.sum (fun _ : ι => Cardinal.continuum.{1}) := Cardinal.sum_le_sum _ _ h
    _ = Cardinal.lift.{1} (Cardinal.mk ι) * Cardinal.lift.{0} Cardinal.continuum.{1} :=
        Cardinal.sum_const _ _
    _ ≤ Cardinal.aleph0 * Cardinal.continuum := by
        apply mul_le_mul'
        · exact Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0
        · first
            | exact (Cardinal.lift_continuum).le
            | simp
    _ = Cardinal.continuum := Cardinal.aleph0_mul_continuum

theorem main : Hypothesis → Result := by
  intro hV L hL T hcount
  haveI : Countable (Idx T) := hcount.to_subtype
  have hcases : ∀ i : Idx T,
      Cardinal.mk (CountableModelClasses (i.1 : L.Theory)) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses (i.1 : L.Theory)) = Cardinal.continuum :=
    fun i => hV L i.1 (idx_complete i)
  have hsurj := sigmaToClasses_surj T
  by_cases hall : ∀ i : Idx T,
      Cardinal.mk (CountableModelClasses (i.1 : L.Theory)) ≤ Cardinal.aleph0
  · left
    haveI : ∀ i : Idx T, Countable (CountableModelClasses (i.1 : L.Theory)) :=
      fun i => Cardinal.mk_le_aleph0_iff.mp (hall i)
    haveI : Countable (CountableModelClasses T) := hsurj.countable
    exact Cardinal.mk_le_aleph0
  · right
    push_neg at hall
    obtain ⟨i0, hi0⟩ := hall
    have hc0 : Cardinal.mk (CountableModelClasses (i0.1 : L.Theory)) = Cardinal.continuum :=
      (hcases i0).resolve_left (not_le.mpr hi0)
    apply le_antisymm
    · refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
      apply sigma_le_continuum
      intro i
      rcases hcases i with h | h
      · exact h.trans Cardinal.aleph0_le_continuum
      · exact h.le
    · rw [← hc0]
      exact Cardinal.mk_le_of_injective (liftClass_injective (subset_of_idx i0))

theorem reverse : Result → Hypothesis := by
  intro hR L hL T hT
  apply hR L T
  apply Set.Subsingleton.countable
  rintro _ ⟨M, rfl⟩ _ ⟨N, rfl⟩
  apply Set.ext
  intro φ
  show (M.1 : Type) ⊨ φ ↔ (N.1 : Type) ⊨ φ
  first
    | exact (hT.realize_sentence_iff φ (M.1 : Type)).trans
        (hT.realize_sentence_iff φ (N.1 : Type)).symm
    | exact (hT.realize_sentence_iff φ).trans (hT.realize_sentence_iff φ).symm
    | exact (Theory.IsComplete.realize_sentence_iff hT φ _).trans
        (Theory.IsComplete.realize_sentence_iff hT φ _).symm
