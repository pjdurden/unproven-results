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
/-- The complete theories of the countable models of `T`: the completions of `T`
that have a countable model. -/
def completionsOf {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  Set.range (fun M : CountableModel T => L.completeTheory M.1)

/-- For every countable theory (not necessarily complete), the number of countable
models up to isomorphism is countable, or continuum, or exactly the number of its
completions having a countable model. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum ∨
    Cardinal.mk (CountableModelClasses T) = Cardinal.lift.{1} (Cardinal.mk (completionsOf T))

-- @@ Proof
open FirstOrder FirstOrder.Language Cardinal

section VaughtProof

variable {L : FirstOrder.Language.{0, 0}} {T : L.Theory}

def thy (M : CountableModel T) : L.Theory := L.completeTheory M.1

lemma thy_iso {M N : CountableModel T} (e : M.1 ≃[L] N.1) : thy M = thy N := by
  apply Set.ext
  intro φ
  exact FirstOrder.Language.StrongHomClass.realize_sentence e φ

lemma isoRel_equivalence : Equivalence (CountableModelIsoRel T) := by
  refine ⟨fun M => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · exact Nonempty.intro (FirstOrder.Language.Equiv.refl L _)
  · exact Nonempty.intro (Classical.choice h).symm
  · exact Nonempty.intro ((Classical.choice h2).comp (Classical.choice h1))

lemma quot_exact {M N : CountableModel T}
    (h : Quot.mk (CountableModelIsoRel T) M = Quot.mk (CountableModelIsoRel T) N) :
    CountableModelIsoRel T M N := by
  let s : Setoid (CountableModel T) := ⟨CountableModelIsoRel T, isoRel_equivalence⟩
  exact @Quotient.exact _ s M N h

def thyQ : CountableModelClasses T → L.Theory :=
  Quot.lift (fun M : CountableModel T => thy M)
    (fun M N (h : CountableModelIsoRel T M N) => thy_iso (Classical.choice h))

lemma thyQ_mem (x : CountableModelClasses T) : thyQ x ∈ completionsOf T := by
  obtain ⟨K, rfl⟩ := Quot.exists_rep x
  exact Set.mem_range.2 ⟨K, rfl⟩

lemma model_self (K : CountableModel T) : (K.1 : Type) ⊨ L.completeTheory K.1 :=
  ⟨fun _ h => h⟩

lemma model_of_thy (M : CountableModel T) (N : Type) [L.Structure N] (h : N ⊨ thy M) :
    N ⊨ T := by
  refine ⟨fun φ hφ => ?_⟩
  have hM : (M.1 : Type) ⊨ φ := Theory.realize_sentence_of_mem T hφ
  have hM' : φ ∈ thy M := hM
  have := h
  exact Theory.realize_sentence_of_mem (thy M) hM'

lemma thy_eq_of_model (M : CountableModel T) (N : Type) [L.Structure N] (h : N ⊨ thy M) :
    L.completeTheory N = thy M := by
  have := h
  have key : ∀ ψ : L.Sentence, ψ ∈ thy M → N ⊨ ψ := fun ψ hψ =>
    Theory.realize_sentence_of_mem (thy M) hψ
  apply Set.ext
  intro φ
  constructor
  · intro hN
    by_contra hM
    have h1 : (M.1 : Type) ⊨ φ.not := hM
    have h1' : φ.not ∈ thy M := h1
    have h2 : N ⊨ φ.not := key _ h1'
    exact h2 hN
  · intro hM
    exact key φ hM

def liftT (M : CountableModel T) (N : CountableModel (thy M)) : CountableModel T :=
  haveI : (N.1 : Type) ⊨ T := model_of_thy M (N.1 : Type) N.1.is_model
  Subtype.mk (FirstOrder.Language.Theory.ModelType.mk (N.1 : Type)) N.2

def liftQ (M : CountableModel T) :
    CountableModelClasses (thy M) → CountableModelClasses T :=
  Quot.lift (fun N : CountableModel (thy M) => Quot.mk (CountableModelIsoRel T) (liftT M N))
    (fun N N' (h : CountableModelIsoRel (thy M) N N') => Quot.sound h)

lemma liftQ_injective (M : CountableModel T) : Function.Injective (liftQ M) := by
  intro x y h
  obtain ⟨N, rfl⟩ := Quot.exists_rep x
  obtain ⟨N', rfl⟩ := Quot.exists_rep y
  have h' : CountableModelIsoRel T (liftT M N) (liftT M N') := quot_exact h
  exact Quot.sound h'

lemma liftQ_mem (M : CountableModel T) (y : CountableModelClasses (thy M)) :
    thyQ (liftQ M y) = thy M := by
  obtain ⟨N, rfl⟩ := Quot.exists_rep y
  exact thy_eq_of_model M (N.1 : Type) N.1.is_model

def toFiber (M : CountableModel T) (y : CountableModelClasses (thy M)) :
    {x : CountableModelClasses T // thyQ x = thy M} :=
  ⟨liftQ M y, liftQ_mem M y⟩

lemma toFiber_inj (M : CountableModel T) : Function.Injective (toFiber M) :=
  fun _ _ h => liftQ_injective M (congrArg Subtype.val h)

lemma toFiber_surj (M : CountableModel T) : Function.Surjective (toFiber M) := by
  rintro ⟨x, hx⟩
  obtain ⟨K, rfl⟩ := Quot.exists_rep x
  have hK : thy K = thy M := hx
  have hm : (K.1 : Type) ⊨ thy M := by
    rw [← hK]
    exact model_self K
  haveI : (K.1 : Type) ⊨ thy M := hm
  let K' : CountableModel (thy M) :=
    Subtype.mk (FirstOrder.Language.Theory.ModelType.mk (K.1 : Type)) K.2
  refine ⟨Quot.mk (CountableModelIsoRel (thy M)) K', ?_⟩
  apply Subtype.ext
  first
  | rfl
  | exact Quot.sound (Nonempty.intro (FirstOrder.Language.Equiv.refl L _))

lemma fiber_card (M : CountableModel T) :
    #(CountableModelClasses (thy M)) = #{x : CountableModelClasses T // thyQ x = thy M} :=
  Cardinal.mk_congr (_root_.Equiv.ofBijective (toFiber M) ⟨toFiber_inj M, toFiber_surj M⟩)

lemma fiber_le_thy (K : CountableModel T) {c : Cardinal.{1}}
    (hc : #(CountableModelClasses (thy K)) ≤ c) {β : Type 1}
    (g : CountableModelClasses T → β) (b : β)
    (hg : ∀ x, g x = b → thyQ x = thy K) : #{x // g x = b} ≤ c := by
  have h1 : #{x // g x = b} ≤ #{x : CountableModelClasses T // thyQ x = thy K} := by
    refine Cardinal.mk_le_of_injective (f := fun x => (⟨x.1, hg x.1 x.2⟩ :
      {x : CountableModelClasses T // thyQ x = thy K})) ?_
    intro x y h
    apply Subtype.ext
    have h2 := congrArg Subtype.val h
    exact h2
  rw [← fiber_card K] at h1
  exact h1.trans hc

lemma fiber_bound {β : Type 1} (g : CountableModelClasses T → β)
    (hg : ∀ x y, g x = g y → thyQ x = thyQ y) {c : Cardinal.{1}}
    (hc : ∀ K : CountableModel T, #(CountableModelClasses (thy K)) ≤ c) (b : β) :
    #{x // g x = b} ≤ c := by
  rcases isEmpty_or_nonempty {x // g x = b} with h | ⟨⟨x0, hx0⟩⟩
  · first
    | (rw [Cardinal.mk_eq_zero]; exact zero_le _)
    | (simp; done)
  · obtain ⟨K, rfl⟩ := Quot.exists_rep x0
    exact fiber_le_thy K (hc K) g b
      (fun x hx => hg x (Quot.mk (CountableModelIsoRel T) K) (hx.trans hx0.symm))

lemma my_mul_bound {α β : Type 1} (c : Cardinal.{1}) (f : α → β)
    (hf : ∀ b, #{a // f a = b} ≤ c) : #α ≤ #β * c := by
  first
  | (rw [← Cardinal.mk_congr (_root_.Equiv.sigmaFiberEquiv f), Cardinal.mk_sigma,
        ← Cardinal.sum_const']
     exact Cardinal.sum_le_sum _ _ hf)
  | exact Cardinal.mk_le_mk_mul_of_mk_preimage_le f hf

lemma sentence_card [Countable L.Symbols] : #L.Sentence ≤ Cardinal.aleph0 := by
  first
  | exact Cardinal.mk_le_aleph0
  | (have hc : L.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
     have h1 : #L.Sentence ≤ #(Σ n, L.BoundedFormula Empty n) :=
       Cardinal.mk_le_of_injective
         (f := fun φ => (⟨0, φ⟩ : Σ n, L.BoundedFormula Empty n)) sigma_mk_injective
     refine h1.trans ((FirstOrder.Language.BoundedFormula.card_le).trans ?_)
     simpa using hc)

lemma theory_card [Countable L.Symbols] : #L.Theory ≤ Cardinal.continuum := by
  have h : #L.Theory = 2 ^ #L.Sentence := Cardinal.mk_set
  rw [h, ← Cardinal.two_power_aleph0]
  first
  | exact Cardinal.power_le_power_left two_ne_zero sentence_card
  | exact Cardinal.power_le_power_left (by norm_num) sentence_card

lemma thy_complete (K : CountableModel T) : (thy K).IsComplete := by
  first
  | exact completeTheory.isComplete L (K.1 : Type)
  | exact completeTheory.isComplete (L := L) (M := (K.1 : Type))
  | exact (completeTheory.isMaximal L (K.1 : Type)).isComplete
  | exact completeTheory.isComplete

lemma vc_thy (hV : Hypothesis) [Countable L.Symbols] (K : CountableModel T) :
    #(CountableModelClasses (thy K)) ≤ Cardinal.aleph0 ∨
      #(CountableModelClasses (thy K)) = Cardinal.continuum := by
  unfold Hypothesis at hV
  exact hV L (thy K) (thy_complete K)

end VaughtProof

theorem main : Hypothesis → Result := by
  intro hV
  unfold Result
  intro L _ T
  have hvc : ∀ K : CountableModel T, #(CountableModelClasses (thy K)) ≤ Cardinal.aleph0 ∨
      #(CountableModelClasses (thy K)) = Cardinal.continuum := fun K => vc_thy hV K
  by_cases h1 : ∃ K : CountableModel T,
      #(CountableModelClasses (thy K)) = Cardinal.continuum
  · right
    left
    obtain ⟨K, hK⟩ := h1
    have hcK : ∀ K' : CountableModel T,
        #(CountableModelClasses (thy K')) ≤ Cardinal.continuum := by
      intro K'
      rcases hvc K' with h | h
      · exact h.trans Cardinal.aleph0_le_continuum
      · exact h.le
    let f1 : CountableModelClasses T → ULift.{1} L.Theory := fun x => ULift.up (thyQ x)
    have hup : #(CountableModelClasses T) ≤ #(ULift.{1} L.Theory) * Cardinal.continuum :=
      my_mul_bound Cardinal.continuum f1
        (fiber_bound f1 (fun x y h => congrArg ULift.down h) hcK)
    have hth : #(ULift.{1} L.Theory) ≤ Cardinal.continuum := by
      rw [Cardinal.mk_uLift]
      first
      | exact (Cardinal.lift_le.2 (theory_card (L := L))).trans_eq Cardinal.lift_continuum
      | simpa using theory_card (L := L)
    have hlow : Cardinal.continuum ≤ #(CountableModelClasses T) := by
      rw [← hK, fiber_card K]
      exact Cardinal.mk_subtype_le _
    refine le_antisymm ?_ hlow
    calc #(CountableModelClasses T) ≤ #(ULift.{1} L.Theory) * Cardinal.continuum := hup
      _ ≤ Cardinal.continuum * Cardinal.continuum := by
        first
        | exact mul_le_mul_right' hth _
        | gcongr
        | exact mul_le_mul' hth le_rfl
      _ = Cardinal.continuum := Cardinal.continuum_mul_self
  · push_neg at h1
    have hcK : ∀ K : CountableModel T,
        #(CountableModelClasses (thy K)) ≤ Cardinal.aleph0 := by
      intro K
      rcases hvc K with h | h
      · exact h
      · exact absurd h (h1 K)
    let g : CountableModelClasses T → ULift.{1} (completionsOf T) :=
      fun x => ULift.up ⟨thyQ x, thyQ_mem x⟩
    have hup : #(CountableModelClasses T) ≤
        #(ULift.{1} (completionsOf T)) * Cardinal.aleph0 :=
      my_mul_bound Cardinal.aleph0 g (fiber_bound g
        (fun x y h => congrArg (fun (u : ULift.{1} (completionsOf T)) => u.down.1) h) hcK)
    have hsurj : Function.Surjective g := by
      rintro ⟨⟨S, K, rfl⟩⟩
      exact ⟨Quot.mk (CountableModelIsoRel T) K, rfl⟩
    have hlow : #(ULift.{1} (completionsOf T)) ≤ #(CountableModelClasses T) :=
      Cardinal.mk_le_of_surjective hsurj
    rw [Cardinal.mk_uLift] at hup hlow
    by_cases h2 : Cardinal.lift.{1} #(completionsOf T) ≤ Cardinal.aleph0
    · left
      calc #(CountableModelClasses T)
          ≤ Cardinal.lift.{1} #(completionsOf T) * Cardinal.aleph0 := hup
        _ ≤ Cardinal.aleph0 * Cardinal.aleph0 := by
          first
          | exact mul_le_mul_right' h2 _
          | gcongr
          | exact mul_le_mul' h2 le_rfl
        _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
    · right
      right
      push_neg at h2
      refine le_antisymm ?_ hlow
      calc #(CountableModelClasses T)
          ≤ Cardinal.lift.{1} #(completionsOf T) * Cardinal.aleph0 := hup
        _ = Cardinal.lift.{1} #(completionsOf T) := by
          rw [Cardinal.mul_eq_max h2.le le_rfl, max_eq_left h2.le]
