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
/-- Vaught's dichotomy for an arbitrary, possibly incomplete, theory in a countable
language: the number of countable models up to isomorphism is either at most
countable or exactly the continuum. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language Cardinal Classical

section VaughtAux

variable {L : FirstOrder.Language.{0, 0}}

def vcRep {T : L.Theory} (q : CountableModelClasses T) : CountableModel T := Quot.out q

theorem vcMkRep {T : L.Theory} (q : CountableModelClasses T) :
    (Quot.mk (CountableModelIsoRel T) (vcRep q) : CountableModelClasses T) = q :=
  Quot.out_eq q

def vcP {T : L.Theory} (A : CountableModel T) : CountableModelClasses T → Prop :=
  Quot.lift (fun C => CountableModelIsoRel T A C) (fun C D hCD => by
    obtain ⟨e⟩ := hCD
    apply propext
    constructor
    · intro hC
      obtain ⟨e'⟩ := hC
      exact Nonempty.intro (e.comp e')
    · intro hD
      obtain ⟨e'⟩ := hD
      exact Nonempty.intro (e.symm.comp e'))

theorem vc_rel_of_mk_eq {T : L.Theory} {A B : CountableModel T}
    (h : (Quot.mk (CountableModelIsoRel T) A : CountableModelClasses T) =
      Quot.mk (CountableModelIsoRel T) B) :
    CountableModelIsoRel T A B := by
  have hA : vcP A (Quot.mk (CountableModelIsoRel T) A) := by
    show Nonempty (A.1 ≃[L] A.1)
    exact Nonempty.intro (FirstOrder.Language.Equiv.refl L _)
  rw [h] at hA
  exact hA

theorem vc_eq_of_iso {T : L.Theory} {q1 q2 : CountableModelClasses T}
    (e : (vcRep q1).1 ≃[L] (vcRep q2).1) : q1 = q2 := by
  have h : (Quot.mk (CountableModelIsoRel T) (vcRep q1) : CountableModelClasses T) =
      (Quot.mk (CountableModelIsoRel T) (vcRep q2) : CountableModelClasses T) :=
    Quot.sound (Nonempty.intro e)
  exact (vcMkRep q1).symm.trans (h.trans (vcMkRep q2))

theorem vc_real_of_mem {T : L.Theory} (M : Type) [L.Structure M] [h : M ⊨ T]
    {φ : L.Sentence} (hφ : φ ∈ T) : M ⊨ φ := by
  exact Theory.realize_sentence_of_mem T hφ

theorem vc_model_of {T : L.Theory} (M : Type) [L.Structure M]
    (h : ∀ φ ∈ T, M ⊨ φ) : M ⊨ T := by
  exact (Theory.model_iff T).2 h

theorem vc_real_not_iff (M : Type) [L.Structure M] (φ : L.Sentence) :
    M ⊨ φ.not ↔ ¬ M ⊨ φ := by
  exact Sentence.realize_not M

theorem vc_models_of_mem {T : L.Theory} {φ : L.Sentence} (h : φ ∈ T) : T ⊨ᵇ φ := by
  exact Theory.models_sentence_of_mem h

def vcChi {T : L.Theory} (A : CountableModel T) (φ : L.Sentence) : ℕ :=
  if A.1 ⊨ φ then 1 else 0

theorem vc_chi_eq_of_rel {T : L.Theory} {A B : CountableModel T}
    (h : CountableModelIsoRel T A B) : vcChi A = vcChi B := by
  obtain ⟨e⟩ := h
  funext φ
  have key : (A.1 ⊨ φ) ↔ (B.1 ⊨ φ) := by
    exact FirstOrder.Language.StrongHomClass.realize_sentence e φ
  show (if A.1 ⊨ φ then 1 else 0) = (if B.1 ⊨ φ then 1 else 0)
  by_cases hA : A.1 ⊨ φ
  · rw [if_pos hA, if_pos (key.1 hA)]
  · rw [if_neg hA, if_neg (fun hB => hA (key.2 hB))]

def vcGood (T : L.Theory) : Set (L.Sentence → ℕ) :=
  (⋂ φ : T, {f | f φ.1 = 1}) ∩ ((⋂ φ : L.Sentence, {f | f φ ≤ 1}) ∩
    ((⋂ φ : L.Sentence, {f | f φ.not = 1 - f φ}) ∩
      ⋂ F : Finset L.Sentence, {f | (∀ φ ∈ F, f φ = 1) →
        Theory.IsSatisfiable (L := L) (F : Set L.Sentence)}))

theorem vc_mem_good {T : L.Theory} {f : L.Sentence → ℕ} : f ∈ vcGood T ↔
    (∀ φ ∈ T, f φ = 1) ∧ (∀ φ : L.Sentence, f φ ≤ 1) ∧
      (∀ φ : L.Sentence, f φ.not = 1 - f φ) ∧
        ∀ F : Finset L.Sentence, (∀ φ ∈ F, f φ = 1) →
          Theory.IsSatisfiable (L := L) (F : Set L.Sentence) := by
  first
  | (simp only [vcGood, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq,
      Subtype.forall]; done)
  | (simp only [vcGood, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq,
      Subtype.forall, Subtype.coe_mk]; done)
  | (simp [vcGood]; done)

theorem vc_isClosed_good (T : L.Theory) : IsClosed (vcGood T) := by
  have hc : ∀ (φ : L.Sentence) (n : ℕ), IsClopen {f : L.Sentence → ℕ | f φ = n} := by
    intro φ n
    first
    | exact (isClopen_discrete {n}).preimage (continuous_apply φ)
    | exact IsClopen.preimage (isClopen_discrete _) (continuous_apply φ)
  refine (isClosed_iInter fun φ : ↥T => (hc φ.1 1).isClosed).inter
    ((isClosed_iInter fun φ : L.Sentence => ?_).inter
      ((isClosed_iInter fun φ : L.Sentence => ?_).inter
        (isClosed_iInter fun F : Finset L.Sentence => ?_)))
  · show IsClosed {f : L.Sentence → ℕ | f φ ≤ 1}
    have e : {f : L.Sentence → ℕ | f φ ≤ 1} =
        {f : L.Sentence → ℕ | f φ = 0} ∪ {f : L.Sentence → ℕ | f φ = 1} := by
      ext f
      show f φ ≤ 1 ↔ (f φ = 0 ∨ f φ = 1)
      omega
    rw [e]
    exact (hc φ 0).isClosed.union (hc φ 1).isClosed
  · exact isClosed_eq (f := fun f : L.Sentence → ℕ => f φ.not)
      (g := fun f : L.Sentence → ℕ => 1 - f φ) (continuous_apply _)
      ((continuous_of_discreteTopology (f := fun n : ℕ => 1 - n)).comp (continuous_apply φ))
  · by_cases hP : Theory.IsSatisfiable (L := L) (F : Set L.Sentence)
    · have e : {f : L.Sentence → ℕ | (∀ φ ∈ F, f φ = 1) →
          Theory.IsSatisfiable (L := L) (F : Set L.Sentence)} = Set.univ := by
        ext f
        simp [hP]
      rw [e]
      exact isClosed_univ
    · have e : {f : L.Sentence → ℕ | (∀ φ ∈ F, f φ = 1) →
          Theory.IsSatisfiable (L := L) (F : Set L.Sentence)} =
          (⋂ φ ∈ F, {f : L.Sentence → ℕ | f φ = 1})ᶜ := by
        ext f
        first
        | (simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter, hP, imp_false]; done)
        | (simp [hP]; done)
      rw [e]
      exact (isOpen_biInter_finset fun φ _ => (hc φ 1).isOpen).isClosed_compl

def vcThy (f : L.Sentence → ℕ) : L.Theory := {φ | f φ = 1}

theorem vc_model_thy {T : L.Theory} {f : L.Sentence → ℕ} (A : CountableModel T)
    (hA : vcChi A = f) : (A.1 : Type) ⊨ vcThy f := by
  apply vc_model_of
  intro φ hφ
  have h1 : vcChi A φ = 1 := by rw [hA]; exact hφ
  by_contra hn
  have h2 : vcChi A φ = 0 := by
    show (if A.1 ⊨ φ then 1 else 0) = 0
    rw [if_neg hn]
  omega

theorem vc_chi_mem {T : L.Theory} (A : CountableModel T) : vcChi A ∈ vcGood T := by
  rw [vc_mem_good]
  refine ⟨fun φ hφ => ?_, fun φ => ?_, fun φ => ?_, fun F hF => ?_⟩
  · show (if A.1 ⊨ φ then 1 else 0) = 1
    rw [if_pos (vc_real_of_mem (T := T) A.1 hφ)]
  · show (if A.1 ⊨ φ then 1 else 0) ≤ 1
    split_ifs <;> omega
  · show (if A.1 ⊨ φ.not then 1 else 0) = 1 - (if A.1 ⊨ φ then 1 else 0)
    by_cases h : A.1 ⊨ φ
    · rw [if_neg (fun h' => (vc_real_not_iff _ φ).1 h' h), if_pos h]
    · rw [if_pos ((vc_real_not_iff _ φ).2 h), if_neg h]
  · have hm : (A.1 : Type) ⊨ (F : Set L.Sentence) := by
      apply vc_model_of
      intro φ hφ
      have h1 : vcChi A φ = 1 := hF φ (Finset.mem_coe.1 hφ)
      by_contra hn
      have h2 : vcChi A φ = 0 := by
        show (if A.1 ⊨ φ then 1 else 0) = 0
        rw [if_neg hn]
      omega
    exact Nonempty.intro (Theory.ModelType.of (F : Set L.Sentence) (A.1 : Type))

theorem vc_exists_model_of_mem [Countable L.Symbols] {T : L.Theory} {f : L.Sentence → ℕ}
    (hf : f ∈ vcGood T) : ∃ A : CountableModel T, vcChi A = f := by
  rw [vc_mem_good] at hf
  obtain ⟨hT, hle, hnot, hfin⟩ := hf
  have hsat : (vcThy f).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    exact hfin F (fun φ hφ => hF (Finset.mem_coe.2 hφ))
  obtain ⟨M⟩ := hsat
  obtain ⟨N, hN⟩ : ∃ N : Theory.ModelType.{0, 0, 0} (vcThy f), Countable N := by
    by_cases hM : Countable M
    · exact ⟨M, hM⟩
    · haveI : Infinite M := by
        by_contra hinf
        haveI : Finite M := not_infinite_iff_finite.1 hinf
        exact hM inferInstance
      obtain ⟨N, hN⟩ := Theory.exists_model_card_eq ⟨M, inferInstance⟩ Cardinal.aleph0.{0}
        le_rfl (by
          first
          | exact Cardinal.lift_le.2 (Cardinal.mk_le_aleph0 (α := L.Symbols))
          | (simp only [Cardinal.lift_id]; exact Cardinal.mk_le_aleph0)
          | (rw [Cardinal.lift_le]; exact Cardinal.mk_le_aleph0))
      exact ⟨N, Cardinal.mk_le_aleph0_iff.1 hN.le⟩
  haveI : (N : Type) ⊨ T :=
    vc_model_of _ (fun φ hφ => vc_real_of_mem (T := vcThy f) (φ := φ) N (hT φ hφ))
  refine ⟨Subtype.mk (Theory.ModelType.of T N) hN, ?_⟩
  funext φ
  show (if (N : Type) ⊨ φ then 1 else 0) = f φ
  by_cases h : (N : Type) ⊨ φ
  · rw [if_pos h]
    by_contra hne
    have h0 : f φ = 0 := by have := hle φ; omega
    have h1 : f φ.not = 1 := by rw [hnot φ, h0]
    have h2 : (N : Type) ⊨ φ.not := vc_real_of_mem (T := vcThy f) (φ := φ.not) N h1
    exact (vc_real_not_iff _ φ).1 h2 h
  · rw [if_neg h]
    by_contra hne
    have h1 : f φ = 1 := by have := hle φ; omega
    exact h (vc_real_of_mem (T := vcThy f) (φ := φ) N h1)

theorem vc_thy_complete [Countable L.Symbols] {T : L.Theory} {f : L.Sentence → ℕ}
    (hf : f ∈ vcGood T) : (vcThy f).IsComplete := by
  obtain ⟨A, hA⟩ := vc_exists_model_of_mem hf
  obtain ⟨_, hle, hnot, _⟩ := vc_mem_good.1 hf
  refine And.intro ?_ (fun φ => ?_)
  · haveI := vc_model_thy A hA
    exact Nonempty.intro (Theory.ModelType.of _ A.1)
  · by_cases h : f φ = 1
    · exact Or.inl (vc_models_of_mem (T := vcThy f) (φ := φ) h)
    · refine Or.inr (vc_models_of_mem (T := vcThy f) (φ := φ.not) ?_)
      show f φ.not = 1
      have := hle φ
      rw [hnot φ]
      omega

def vcFib (T : L.Theory) (f : L.Sentence → ℕ) : Set (CountableModelClasses T) :=
  {q | vcChi (vcRep q) = f}

def vcToThy {T : L.Theory} {f : L.Sentence → ℕ} (A : CountableModel T) (hA : vcChi A = f) :
    CountableModel (vcThy f) :=
  haveI := vc_model_thy A hA
  Subtype.mk (Theory.ModelType.of (vcThy f) A.1) A.2

theorem vc_card_fib_le {T : L.Theory} {f : L.Sentence → ℕ} :
    #(vcFib T f) ≤ #(CountableModelClasses (vcThy f)) := by
  refine Cardinal.mk_le_of_injective (f := fun q : vcFib T f =>
    (Quot.mk (CountableModelIsoRel (vcThy f)) (vcToThy (vcRep q.1) q.2) :
      CountableModelClasses (vcThy f))) ?_
  intro q1 q2 h
  obtain ⟨e⟩ := vc_rel_of_mk_eq h
  exact Subtype.ext (vc_eq_of_iso (q1 := q1.1) (q2 := q2.1) e)

def vcOfThy {T : L.Theory} {f : L.Sentence → ℕ} (hT : ∀ φ ∈ T, f φ = 1)
    (A : CountableModel (vcThy f)) : CountableModel T :=
  haveI : (A.1 : Type) ⊨ T :=
    vc_model_of _ (fun φ hφ => vc_real_of_mem (T := vcThy f) (φ := φ) A.1 (hT φ hφ))
  Subtype.mk (Theory.ModelType.of T A.1) A.2

theorem vc_card_thy_le {T : L.Theory} {f : L.Sentence → ℕ} (hT : ∀ φ ∈ T, f φ = 1) :
    #(CountableModelClasses (vcThy f)) ≤ #(CountableModelClasses T) := by
  refine Cardinal.mk_le_of_injective (f := fun q : CountableModelClasses (vcThy f) =>
    (Quot.mk (CountableModelIsoRel T) (vcOfThy hT (vcRep q)) : CountableModelClasses T)) ?_
  intro q1 q2 h
  obtain ⟨e⟩ := vc_rel_of_mk_eq h
  exact vc_eq_of_iso (q1 := q1) (q2 := q2) e

def vcToSig {T : L.Theory} (q : CountableModelClasses T) : Σ f : vcGood T, vcFib T f.1 :=
  ⟨⟨vcChi (vcRep q), vc_chi_mem (vcRep q)⟩, ⟨q, rfl⟩⟩

theorem vc_toSig_inj {T : L.Theory} : Function.Injective (vcToSig (T := T)) := by
  intro q1 q2 h
  have := congrArg (fun s : (Σ f : vcGood T, vcFib T f.1) => (s.2.1 : CountableModelClasses T)) h
  exact this

def vcInl (x : Σ l, L.Functions l) : L.Symbols := Sum.inl x

def vcInr (x : Σ l, L.Relations l) : L.Symbols := Sum.inr x

theorem vc_countable_sentence [Countable L.Symbols] : Countable L.Sentence := by
  first
  | infer_instance
  | (haveI : Countable (Σ l, L.Functions l) :=
        Function.Injective.countable (f := vcInl (L := L)) (fun a b h => Sum.inl_injective h)
     haveI : Countable (Σ l, L.Relations l) :=
        Function.Injective.countable (f := vcInr (L := L)) (fun a b h => Sum.inr_injective h)
     first
     | infer_instance
     | (show Countable (L.BoundedFormula Empty 0); infer_instance))
  | (have h1 : #(Σ n, L.BoundedFormula Empty n) ≤ ℵ₀ := by
       refine (FirstOrder.Language.BoundedFormula.card_le (L := L) (α := Empty)).trans ?_
       have hL : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0 (α := L.Symbols)
       simp [hL]
     haveI : Countable (Σ n, L.BoundedFormula Empty n) := Cardinal.mk_le_aleph0_iff.1 h1
     exact Function.Injective.countable
       (f := fun φ : L.Sentence => (⟨0, φ⟩ : Σ n, L.BoundedFormula Empty n))
       (fun a b h => by simpa using h))

theorem vc_card_cantor : #(ℕ → Bool) = 𝔠 := by
  first
  | (rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0])
  | (rw [← Cardinal.power_def]; simp; done)
  | (simp; done)

theorem vc_card_good_le [Countable L.Symbols] (T : L.Theory) : #(vcGood T) ≤ 𝔠 := by
  haveI : Countable L.Sentence := vc_countable_sentence
  haveI : Nonempty L.Sentence := ⟨BoundedFormula.falsum⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat L.Sentence
  have hinj : Function.Injective
      (fun f : vcGood T => fun n : ℕ => decide (f.1 (s n) = 1)) := by
    intro f g h
    apply Subtype.ext
    funext φ
    obtain ⟨n, rfl⟩ := hs φ
    have h1 := congrFun h n
    have hf := (vc_mem_good.1 f.2).2.1 (s n)
    have hg := (vc_mem_good.1 g.2).2.1 (s n)
    have key : (f.1 (s n) = 1) ↔ (g.1 (s n) = 1) := by
      first
      | exact decide_eq_decide.1 h1
      | simpa using h1
    by_cases a : f.1 (s n) = 1
    · have b := key.1 a
      omega
    · have b : ¬ g.1 (s n) = 1 := fun b => a (key.2 b)
      omega
  calc #(vcGood T) ≤ #(ℕ → Bool) := Cardinal.mk_le_of_injective hinj
    _ = 𝔠 := vc_card_cantor

theorem vc_upper [Countable L.Symbols] {T : L.Theory}
    (hB : ∀ f ∈ vcGood T, #(CountableModelClasses (vcThy f)) ≤ 𝔠) :
    #(CountableModelClasses T) ≤ 𝔠 := by
  have hU : #(ULift.{1} (ℕ → Bool)) = 𝔠 := by
    first
    | (rw [Cardinal.mk_uLift, vc_card_cantor, Cardinal.lift_continuum])
    | (simp [vc_card_cantor]; done)
  have hfib : ∀ f : vcGood T, Nonempty (vcFib T f.1 ↪ ULift.{1} (ℕ → Bool)) := by
    intro f
    rw [← Cardinal.le_def, hU]
    exact (vc_card_fib_le (T := T) (f := f.1)).trans (hB f.1 f.2)
  let E : ∀ f : vcGood T, vcFib T f.1 ↪ ULift.{1} (ℕ → Bool) :=
    fun f => Classical.choice (hfib f)
  have hG : Function.Injective (fun s : (Σ f : vcGood T, vcFib T f.1) =>
      ((s.1, E s.1 s.2) : vcGood T × ULift.{1} (ℕ → Bool))) := by
    rintro ⟨f, x⟩ ⟨g, y⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hfg, h2⟩ := h
    subst hfg
    have h3 := (E _).injective h2
    subst h3
    rfl
  have h1 : #(CountableModelClasses T) ≤ #(vcGood T × ULift.{1} (ℕ → Bool)) :=
    Cardinal.mk_le_of_injective (hG.comp vc_toSig_inj)
  refine h1.trans ?_
  rw [Cardinal.mk_prod, Cardinal.lift_uzero, hU]
  have a1 : Cardinal.lift.{1} #(vcGood T) ≤ Cardinal.lift.{1} 𝔠 :=
    Cardinal.lift_le.2 (vc_card_good_le T)
  rw [Cardinal.lift_continuum] at a1
  calc Cardinal.lift.{1} #(vcGood T) * 𝔠 ≤ 𝔠 * 𝔠 := by
        first
        | exact mul_le_mul_right' a1 _
        | exact mul_le_mul' a1 le_rfl
        | gcongr
    _ = 𝔠 := Cardinal.continuum_mul_self

theorem vc_countable_case {T : L.Theory} (hS : (vcGood T).Countable)
    (hB : ∀ f ∈ vcGood T, #(CountableModelClasses (vcThy f)) ≤ ℵ₀) :
    #(CountableModelClasses T) ≤ ℵ₀ := by
  haveI : Countable (vcGood T) := hS.to_subtype
  haveI : ∀ f : vcGood T, Countable (vcFib T f.1) := fun f =>
    Cardinal.mk_le_aleph0_iff.1 ((vc_card_fib_le (T := T) (f := f.1)).trans (hB f.1 f.2))
  haveI : Countable (CountableModelClasses T) := vc_toSig_inj.countable
  exact Cardinal.mk_le_aleph0

theorem vc_perfect_case [Countable L.Symbols] {T : L.Theory} (hS : ¬ (vcGood T).Countable) :
    𝔠 ≤ #(CountableModelClasses T) := by
  haveI : Countable L.Sentence := vc_countable_sentence
  obtain ⟨g, hg⟩ := (vc_isClosed_good T).exists_nat_bool_injection_of_not_countable hS
  have hgr : Set.range g ⊆ vcGood T := by
    first
    | exact hg.1
    | exact hg.2.1
    | exact hg.2.2
  have hginj : Function.Injective g := by
    first
    | exact hg.2.2
    | exact hg.2.1
    | exact hg.1
  have hreal : ∀ x, ∃ A : CountableModel T, vcChi A = g x :=
    fun x => vc_exists_model_of_mem (hgr (Set.mem_range_self x))
  choose A hA using hreal
  have hinj : Function.Injective
      (fun x => (Quot.mk (CountableModelIsoRel T) (A x) : CountableModelClasses T)) := by
    intro x y hxy
    apply hginj
    rw [← hA x, ← hA y]
    exact vc_chi_eq_of_rel (vc_rel_of_mk_eq hxy)
  have h1 : Cardinal.lift.{1} #(ℕ → Bool) ≤ Cardinal.lift.{0} #(CountableModelClasses T) := by
    first
    | exact Cardinal.lift_mk_le_lift_mk_of_injective hinj
    | exact Cardinal.lift_mk_le'.2 ⟨⟨_, hinj⟩⟩
  first
  | (rw [vc_card_cantor, Cardinal.lift_continuum, Cardinal.lift_uzero] at h1; exact h1)
  | simpa [vc_card_cantor] using h1

end VaughtAux

theorem main : Hypothesis → Result := by
  intro hyp L inst T
  have hQ : ∀ f ∈ vcGood T, #(CountableModelClasses (vcThy f)) ≤ ℵ₀ ∨
      #(CountableModelClasses (vcThy f)) = 𝔠 :=
    fun f hf => hyp L (vcThy f) (vc_thy_complete hf)
  have hupper : #(CountableModelClasses T) ≤ 𝔠 := vc_upper (fun f hf => by
    rcases hQ f hf with h | h
    · exact h.trans Cardinal.aleph0_le_continuum
    · exact h.le)
  by_cases hS : (vcGood T).Countable
  · by_cases hB : ∀ f ∈ vcGood T, #(CountableModelClasses (vcThy f)) ≤ ℵ₀
    · exact Or.inl (vc_countable_case hS hB)
    · push_neg at hB
      obtain ⟨f, hf, hlt⟩ := hB
      have h1 : #(CountableModelClasses (vcThy f)) = 𝔠 :=
        (hQ f hf).resolve_left (not_le.2 hlt)
      refine Or.inr (le_antisymm hupper ?_)
      rw [← h1]
      exact vc_card_thy_le (vc_mem_good.1 hf).1
  · exact Or.inr (le_antisymm hupper (vc_perfect_case hS))

theorem reverse : Result → Hypothesis := by
  intro h L inst T _
  exact h L T
