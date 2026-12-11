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

/-- Countable models of `T` together with an ordered tuple of `n + 1` points. -/
abbrev PointedCountableModel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (n : ℕ) :
    Type 1 :=
  Σ M : CountableModel T, (Fin (n + 1) → (M.1 : Type))

/-- Isomorphism of pointed models: an `L`-isomorphism carrying the tuple to the tuple. -/
abbrev PointedIsoRel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (n : ℕ)
    (x y : PointedCountableModel T n) : Prop :=
  ∃ e : x.1.1 ≃[L] y.1.1, ∀ i, e (x.2 i) = y.2 i

/-- Isomorphism classes of countable models of `T` with `n + 1` named points. -/
def PointedClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (n : ℕ) : Type 1 :=
  Quot (PointedIsoRel T n)

/-- Vaught's dichotomy for countable models with finitely many named points. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete → ∀ n : ℕ,
      Cardinal.mk (PointedClasses T n) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (PointedClasses T n) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

theorem exists_iso_of_mk_eq {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    {M N : CountableModel T}
    (h : (Quot.mk (CountableModelIsoRel T) M : CountableModelClasses T) = Quot.mk _ N) :
    Nonempty (M.1 ≃[L] N.1) := by
  have resp : ∀ a b : CountableModel T, CountableModelIsoRel T a b →
      Nonempty (M.1 ≃[L] a.1) = Nonempty (M.1 ≃[L] b.1) := by
    intro a b hab
    obtain ⟨e⟩ := hab
    exact propext ⟨fun ⟨g⟩ => ⟨e.comp g⟩, fun ⟨g⟩ => ⟨e.symm.comp g⟩⟩
  have key := congrArg
    (Quot.lift (fun K : CountableModel T => Nonempty (M.1 ≃[L] K.1)) resp) h
  exact cast key (Nonempty.intro (FirstOrder.Language.Equiv.refl L M.1))

theorem mk_classes_le_pointed {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (n : ℕ) :
    Cardinal.mk (CountableModelClasses T) ≤ Cardinal.mk (PointedClasses T n) := by
  have resp : ∀ x y : PointedCountableModel T n, PointedIsoRel T n x y →
      (Quot.mk (CountableModelIsoRel T) x.1 : CountableModelClasses T) = Quot.mk _ y.1 := by
    intro x y hxy
    obtain ⟨e, -⟩ := hxy
    exact Quot.sound (Nonempty.intro e)
  refine Cardinal.mk_le_of_surjective
    (f := (Quot.lift (fun x : PointedCountableModel T n =>
      (Quot.mk (CountableModelIsoRel T) x.1 : CountableModelClasses T)) resp :
        PointedClasses T n → CountableModelClasses T)) ?_
  intro c
  rcases Quot.exists_rep c with ⟨M, rfl⟩
  obtain ⟨a⟩ : Nonempty (M.1 : Type) := inferInstance
  exact ⟨Quot.mk _ ⟨M, fun _ => a⟩, rfl⟩

theorem mk_pointed_le {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (n : ℕ) :
    Cardinal.mk (PointedClasses T n) ≤
      Cardinal.mk (CountableModelClasses T × ULift.{1} ℕ) := by
  have hen : ∀ c : CountableModelClasses T,
      ∃ f : ℕ → (Fin (n + 1) → ((Quot.out c).1 : Type)), Function.Surjective f := by
    intro c
    have : Countable ((Quot.out c).1 : Type) := (Quot.out c).2
    exact exists_surjective_nat _
  choose enum henum using hen
  refine Cardinal.mk_le_of_surjective
    (f := fun p : CountableModelClasses T × ULift.{1} ℕ =>
      (Quot.mk (PointedIsoRel T n) ⟨Quot.out p.1, enum p.1 p.2.down⟩ :
        PointedClasses T n)) ?_
  intro q
  obtain ⟨⟨M, v⟩, rfl⟩ := Quot.exists_rep q
  obtain ⟨e⟩ := exists_iso_of_mk_eq (Quot.out_eq (Quot.mk (CountableModelIsoRel T) M))
  obtain ⟨k, hk⟩ := henum (Quot.mk _ M) (fun i => e.symm (v i))
  refine ⟨(Quot.mk _ M, ⟨k⟩), ?_⟩
  apply Quot.sound
  refine ⟨e, fun i => ?_⟩
  show e (enum (Quot.mk _ M) k i) = v i
  rw [hk]
  exact e.apply_symm_apply (v i)

theorem main : Hypothesis → Result := by
  intro hyp L _ T hT n
  have h1 := mk_classes_le_pointed T n
  have h2 := mk_pointed_le T n
  have h3 : Cardinal.mk (ULift.{1} ℕ) = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _
  simp only [Cardinal.mk_prod, Cardinal.lift_id, h3] at h2
  rcases hyp L T hT with hC | hC
  · left
    calc Cardinal.mk (PointedClasses T n)
        ≤ Cardinal.mk (CountableModelClasses T) * Cardinal.aleph0 := h2
      _ ≤ Cardinal.aleph0 * Cardinal.aleph0 := by gcongr
      _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
  · right
    apply le_antisymm
    · calc Cardinal.mk (PointedClasses T n)
          ≤ Cardinal.mk (CountableModelClasses T) * Cardinal.aleph0 := h2
        _ = Cardinal.continuum := by rw [hC, Cardinal.continuum_mul_aleph0]
    · rw [← hC]
      exact h1
