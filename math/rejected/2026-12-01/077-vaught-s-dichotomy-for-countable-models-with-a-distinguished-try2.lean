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
/-- Countable models of `T` together with a distinguished element. -/
def PointedCountableModel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  Σ M : CountableModel T, M.1

open FirstOrder FirstOrder.Language in
/-- Isomorphism of pointed models: an `L`-isomorphism sending point to point. -/
def PointedIsoRel {L : FirstOrder.Language.{0, 0}} (T : L.Theory)
    (P Q : PointedCountableModel T) : Prop :=
  ∃ f : P.1.1 ≃[L] Q.1.1, f P.2 = Q.2

/-- Isomorphism classes of countable pointed models of `T`. -/
def PointedModelClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  Quot (PointedIsoRel T)

open FirstOrder FirstOrder.Language in
/-- For a complete theory in a countable language, the number of countable models with a
distinguished element (equivalently, countable models of `T` with one new constant),
counted up to point-preserving isomorphism, is at most countable or exactly continuum. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      Cardinal.mk (PointedModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (PointedModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

theorem rel_respect {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (M : CountableModel T) (X Y : CountableModel T) (h : CountableModelIsoRel T X Y) :
    CountableModelIsoRel T X M = CountableModelIsoRel T Y M := by
  obtain ⟨g⟩ := h
  apply propext
  constructor
  · rintro ⟨f⟩
    exact Nonempty.intro (f.comp g.symm)
  · rintro ⟨f⟩
    exact Nonempty.intro (f.comp g)

theorem iso_of_mk_eq {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    {M N : CountableModel T}
    (h : Quot.mk (CountableModelIsoRel T) N = Quot.mk (CountableModelIsoRel T) M) :
    CountableModelIsoRel T N M := by
  have h1 := congrArg (Quot.lift (fun X => CountableModelIsoRel T X M) (rel_respect M)) h
  have h2 : CountableModelIsoRel T N M = CountableModelIsoRel T M M := h1
  rw [h2]
  exact Nonempty.intro (FirstOrder.Language.Equiv.refl L _)

theorem pointed_sound {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (P Q : PointedCountableModel T) (f : P.1.1 ≃[L] Q.1.1) (hf : f P.2 = Q.2) :
    Quot.mk (PointedIsoRel T) P = Quot.mk (PointedIsoRel T) Q :=
  Quot.sound (show PointedIsoRel T P Q from Exists.intro f hf)

def forgetPoint {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    PointedModelClasses T → CountableModelClasses T :=
  Quot.lift (fun P => Quot.mk (CountableModelIsoRel T) P.1) (fun P Q h => by
    obtain ⟨f, -⟩ := h
    exact Quot.sound (Nonempty.intro f))

theorem forgetPoint_surjective {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Function.Surjective (forgetPoint T) := by
  intro q
  obtain ⟨M, rfl⟩ := Quot.exists_rep q
  obtain ⟨x⟩ : Nonempty M.1 := inferInstance
  exact ⟨Quot.mk (PointedIsoRel T) (Sigma.mk M x : PointedCountableModel T), rfl⟩

theorem fiber_countable {L : FirstOrder.Language.{0, 0}} (T : L.Theory)
    (b : CountableModelClasses T) :
    Cardinal.mk (forgetPoint T ⁻¹' {b}) ≤ Cardinal.aleph0 := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep b
  haveI : Countable M.1 := M.2
  let g : M.1 → PointedModelClasses T :=
    fun a => Quot.mk (PointedIsoRel T) (Sigma.mk M a : PointedCountableModel T)
  have hsub : forgetPoint T ⁻¹' {Quot.mk (CountableModelIsoRel T) M} ⊆ Set.range g := by
    intro Q hQ
    obtain ⟨⟨N, c⟩, rfl⟩ := Quot.exists_rep Q
    have hQ' : Quot.mk (CountableModelIsoRel T) N = Quot.mk (CountableModelIsoRel T) M := hQ
    obtain ⟨e⟩ := iso_of_mk_eq hQ'
    exact ⟨e c, (pointed_sound (Sigma.mk N c : PointedCountableModel T)
      (Sigma.mk M (e c) : PointedCountableModel T) e rfl).symm⟩
  have hc : (forgetPoint T ⁻¹' {Quot.mk (CountableModelIsoRel T) M}).Countable :=
    (Set.countable_range g).mono hsub
  haveI := hc.to_subtype
  exact Cardinal.mk_le_aleph0

theorem main : Hypothesis → Result := by
  intro hyp L inst T hT
  have hsurj : Function.Surjective (forgetPoint T) := forgetPoint_surjective T
  have hle : Cardinal.mk (PointedModelClasses T) ≤
      Cardinal.mk (CountableModelClasses T) * Cardinal.aleph0 :=
    Cardinal.mk_le_mk_mul_of_mk_preimage_le (forgetPoint T) (fun b => fiber_countable T b)
  rcases hyp L T hT with h | h
  · left
    exact hle.trans ((mul_le_mul' h le_rfl).trans Cardinal.aleph0_mul_aleph0.le)
  · right
    apply le_antisymm
    · exact hle.trans (by rw [h, Cardinal.continuum_mul_aleph0])
    · rw [← h]
      exact Cardinal.mk_le_of_surjective hsurj
