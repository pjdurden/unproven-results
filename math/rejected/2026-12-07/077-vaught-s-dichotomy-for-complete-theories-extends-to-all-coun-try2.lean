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
/-- Every countable first-order theory, complete or not, has at most countably many or
exactly continuum many countable models up to isomorphism. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language Cardinal Classical

theorem vc_iso_realize {L : FirstOrder.Language.{0, 0}} {M N : Type} [L.Structure M]
    [L.Structure N] (g : M ≃[L] N) (φ : L.Sentence) : (M ⊨ φ) ↔ (N ⊨ φ) :=
  StrongHomClass.realize_sentence g φ

theorem vc_model_of_forall {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    {T : L.Theory} (h : ∀ φ ∈ T, M ⊨ φ) : M ⊨ T := ⟨h⟩

theorem vc_realize_of_model {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    {T : L.Theory} (hM : M ⊨ T) {φ : L.Sentence} (h : φ ∈ T) : M ⊨ φ := by
  have := hM
  exact Theory.realize_sentence_of_mem T h

theorem vc_realize_not {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    (φ : L.Sentence) : (M ⊨ φ.not) ↔ ¬ (M ⊨ φ) :=
  Sentence.realize_not M

theorem vc_model_iff {L : FirstOrder.Language.{0, 0}} {M N : Type} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {T : L.Theory} : (M ⊨ T) ↔ (N ⊨ T) :=
  ⟨fun h => vc_model_of_forall fun φ hφ => (vc_iso_realize e φ).1 (vc_realize_of_model h hφ),
   fun h => vc_model_of_forall fun φ hφ => (vc_iso_realize e φ).2 (vc_realize_of_model h hφ)⟩

theorem vc_model_complete {L : FirstOrder.Language.{0, 0}} (M : Type) [L.Structure M] :
    M ⊨ L.completeTheory M :=
  vc_model_of_forall fun _ h => h

theorem vc_complete_isComplete {L : FirstOrder.Language.{0, 0}} (M : Type) [L.Structure M]
    [Nonempty M] : (L.completeTheory M).IsComplete :=
  completeTheory.isComplete L M

theorem vc_sat_of_model {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    [Nonempty M] {T : L.Theory} (h : ∀ φ ∈ T, M ⊨ φ) : T.IsSatisfiable := by
  have : M ⊨ T := vc_model_of_forall h
  exact Theory.Model.isSatisfiable M

theorem vc_equivalence {L : FirstOrder.Language.{0, 0}} (V : L.Theory) :
    Equivalence (CountableModelIsoRel V) := by
  refine ⟨fun M => Nonempty.intro (FirstOrder.Language.Equiv.refl L _), ?_, ?_⟩
  · intro M N h
    obtain ⟨e⟩ : Nonempty (M.1 ≃[L] N.1) := h
    exact Nonempty.intro e.symm
  · intro M N P h1 h2
    obtain ⟨e⟩ : Nonempty (M.1 ≃[L] N.1) := h1
    obtain ⟨f⟩ : Nonempty (N.1 ≃[L] P.1) := h2
    exact Nonempty.intro (f.comp e)

theorem vc_rel_of_eq {L : FirstOrder.Language.{0, 0}} {V : L.Theory} {M N : CountableModel V}
    (h : (Quot.mk (CountableModelIsoRel V) M : CountableModelClasses V) =
      Quot.mk (CountableModelIsoRel V) N) :
    CountableModelIsoRel V M N :=
  @Quotient.exact _ ⟨CountableModelIsoRel V, vc_equivalence V⟩ M N h

/-- A countable model of `U` that happens to satisfy `T`, viewed as a model of `T`. -/
def vcAsT {L : FirstOrder.Language.{0, 0}} {T U : L.Theory} (M : CountableModel U)
    (h : (M.1 : Type) ⊨ T) : CountableModel T :=
  haveI : (M.1 : Type) ⊨ T := h
  ⟨Theory.ModelType.of T (M.1 : Type), M.2⟩

def vcPick {L : FirstOrder.Language.{0, 0}} {T U : L.Theory} (c : CountableModelClasses T)
    (M : CountableModel U) : CountableModelClasses T :=
  if h : (M.1 : Type) ⊨ T then
    (Quot.mk (CountableModelIsoRel T) (vcAsT M h) : CountableModelClasses T)
  else c

theorem vcPick_pos {L : FirstOrder.Language.{0, 0}} {T U : L.Theory}
    (c : CountableModelClasses T) (M : CountableModel U) (h : (M.1 : Type) ⊨ T) :
    vcPick c M = Quot.mk (CountableModelIsoRel T) (vcAsT M h) :=
  dif_pos h

theorem vcPick_neg {L : FirstOrder.Language.{0, 0}} {T U : L.Theory}
    (c : CountableModelClasses T) (M : CountableModel U) (h : ¬ (M.1 : Type) ⊨ T) :
    vcPick c M = c :=
  dif_neg h

def vcToT {L : FirstOrder.Language.{0, 0}} {T U : L.Theory} (c : CountableModelClasses T) :
    CountableModelClasses U → CountableModelClasses T :=
  Quot.lift (vcPick c)
    (by
      intro M N hMN
      obtain ⟨e⟩ : Nonempty (M.1 ≃[L] N.1) := hMN
      have key : ((M.1 : Type) ⊨ T) ↔ ((N.1 : Type) ⊨ T) := vc_model_iff e
      by_cases hM : (M.1 : Type) ⊨ T
      · rw [vcPick_pos c M hM, vcPick_pos c N (key.1 hM)]
        apply Quot.sound
        exact Nonempty.intro e
      · rw [vcPick_neg c M hM, vcPick_neg c N (fun h => hM (key.2 h))])

theorem vcToT_mk {L : FirstOrder.Language.{0, 0}} {T U : L.Theory} (c : CountableModelClasses T)
    (M : CountableModel U) (h : (M.1 : Type) ⊨ T) :
    vcToT c (Quot.mk (CountableModelIsoRel U) M) =
      Quot.mk (CountableModelIsoRel T) (vcAsT M h) :=
  vcPick_pos c M h

def vcSelf {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    CountableModel (L.completeTheory (M.1 : Type)) :=
  haveI : (M.1 : Type) ⊨ L.completeTheory (M.1 : Type) := vc_model_complete _
  ⟨Theory.ModelType.of (L.completeTheory (M.1 : Type)) (M.1 : Type), M.2⟩

theorem vc_surj {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (c : CountableModelClasses T)
    (S : Set L.Theory) (hS : ∀ M : CountableModel T, L.completeTheory (M.1 : Type) ∈ S) :
    Function.Surjective
      (fun p : (Σ U : S, CountableModelClasses (U : L.Theory)) => vcToT c p.2) := by
  intro q
  obtain ⟨M, rfl⟩ := Quot.exists_rep q
  refine ⟨⟨⟨L.completeTheory (M.1 : Type), hS M⟩,
    Quot.mk (CountableModelIsoRel _) (vcSelf M)⟩, ?_⟩
  show vcToT c (Quot.mk (CountableModelIsoRel _) (vcSelf M)) = Quot.mk (CountableModelIsoRel T) M
  have hT : ((vcSelf M).1 : Type) ⊨ T := (inferInstance : (M.1 : Type) ⊨ T)
  rw [vcToT_mk c (vcSelf M) hT]
  apply Quot.sound
  exact Nonempty.intro (FirstOrder.Language.Equiv.refl L (M.1 : Type))

def vcIncl {L : FirstOrder.Language.{0, 0}} {T U : L.Theory} (hTU : T ⊆ U)
    (M : CountableModel U) : CountableModel T :=
  vcAsT M (vc_model_of_forall fun _ hφ =>
    vc_realize_of_model (inferInstance : (M.1 : Type) ⊨ U) (hTU hφ))

def vcInclQ {L : FirstOrder.Language.{0, 0}} {T U : L.Theory} (hTU : T ⊆ U) :
    CountableModelClasses U → CountableModelClasses T :=
  Quot.lift
    (fun M => (Quot.mk (CountableModelIsoRel T) (vcIncl hTU M) : CountableModelClasses T))
    (fun M N h => Quot.sound (by
      obtain ⟨e⟩ : Nonempty (M.1 ≃[L] N.1) := h
      exact Nonempty.intro e))

theorem vc_card_mono {L : FirstOrder.Language.{0, 0}} {T U : L.Theory} (hTU : T ⊆ U) :
    #(CountableModelClasses U) ≤ #(CountableModelClasses T) := by
  refine Cardinal.mk_le_of_injective (f := vcInclQ hTU) ?_
  intro a b hab
  obtain ⟨M, rfl⟩ := Quot.exists_rep a
  obtain ⟨N, rfl⟩ := Quot.exists_rep b
  have h2 : CountableModelIsoRel T (vcIncl hTU M) (vcIncl hTU N) := vc_rel_of_eq hab
  obtain ⟨e⟩ : Nonempty ((vcIncl hTU M).1 ≃[L] (vcIncl hTU N).1) := h2
  apply Quot.sound
  exact Nonempty.intro e

theorem vc_card_le (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] : L.card ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0

theorem vc_card_sentence_le (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] :
    #L.Sentence ≤ ℵ₀ := by
  have h1 : #L.Sentence ≤ #(Σ n, L.BoundedFormula Empty n) := by
    refine Cardinal.mk_le_of_injective
      (f := fun φ : L.Sentence => (⟨0, φ⟩ : Σ n, L.BoundedFormula Empty n)) ?_
    intro a b h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have h2 := (BoundedFormula.card_le (L := L) (α := Empty))
  refine h1.trans (h2.trans (max_le le_rfl ?_))
  have h3 := vc_card_le L
  first
  | (simp only [Cardinal.mk_eq_zero, zero_add, Cardinal.lift_id]; exact h3)
  | simpa using h3

theorem vc_card_theories_le (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols]
    (S : Set L.Theory) : #S ≤ 𝔠 := by
  calc #S ≤ #(Set L.Sentence) := Cardinal.mk_subtype_le _
    _ = 2 ^ #L.Sentence := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero (vc_card_sentence_le L)
    _ = 𝔠 := Cardinal.two_power_aleph0

theorem vc_upper (hyp : Hypothesis) (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols]
    (T : L.Theory) : #(CountableModelClasses T) ≤ 𝔠 := by
  rcases isEmpty_or_nonempty (CountableModelClasses T) with hE | hne
  · rw [Cardinal.mk_eq_zero]
    first
    | exact zero_le
    | exact zero_le _
    | exact bot_le
  have c : CountableModelClasses T := Classical.choice hne
  let S : Set L.Theory := {U | U.IsComplete}
  have hS : ∀ M : CountableModel T, L.completeTheory (M.1 : Type) ∈ S :=
    fun M => vc_complete_isComplete (M.1 : Type)
  have h1 := Cardinal.mk_le_of_surjective (vc_surj c S hS)
  refine h1.trans ?_
  rw [Cardinal.mk_sigma]
  have h2 : ∀ U : S, #(CountableModelClasses (U : L.Theory)) ≤ 𝔠 := fun U =>
    (hyp L U.1 U.2).elim (fun h => h.trans Cardinal.aleph0_le_continuum) le_of_eq
  refine (Cardinal.sum_le_sum _ (fun _ => 𝔠) h2).trans ?_
  have h3 : #S ≤ 𝔠 := vc_card_theories_le L S
  have h4 : Cardinal.lift.{1} #S ≤ 𝔠 := Cardinal.lift_le_continuum.2 h3
  rw [Cardinal.sum_const, Cardinal.lift_uzero]
  exact (mul_le_mul' h4 le_rfl).trans (le_of_eq Cardinal.continuum_mul_self)

/-- Indicator value of a sentence in a model. -/
def vcIndF {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T)
    (φ : L.Sentence) : ℕ :=
  if (M.1 : Type) ⊨ φ then 1 else 0

theorem vcIndF_pos {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T)
    (φ : L.Sentence) (h : (M.1 : Type) ⊨ φ) : vcIndF M φ = 1 :=
  if_pos h

theorem vcIndF_neg {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T)
    (φ : L.Sentence) (h : ¬ (M.1 : Type) ⊨ φ) : vcIndF M φ = 0 :=
  if_neg h

theorem vcIndF_one {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T)
    (φ : L.Sentence) : vcIndF M φ = 1 ↔ (M.1 : Type) ⊨ φ := by
  by_cases h : (M.1 : Type) ⊨ φ
  · rw [vcIndF_pos M φ h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [vcIndF_neg M φ h]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

theorem vcIndF_01 {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T)
    (φ : L.Sentence) : vcIndF M φ = 0 ∨ vcIndF M φ = 1 := by
  by_cases h : (M.1 : Type) ⊨ φ
  · exact Or.inr (vcIndF_pos M φ h)
  · exact Or.inl (vcIndF_neg M φ h)

/-- Indicator of the complete theory of a model. -/
def vcInd {L : FirstOrder.Language.{0, 0}} {T : L.Theory} :
    CountableModelClasses T → (L.Sentence → ℕ) :=
  Quot.lift (fun M : CountableModel T => fun φ : L.Sentence => vcIndF M φ)
    (by
      intro M N h
      obtain ⟨e⟩ : Nonempty (M.1 ≃[L] N.1) := h
      funext φ
      show vcIndF M φ = vcIndF N φ
      by_cases hφ : (M.1 : Type) ⊨ φ
      · rw [vcIndF_pos M φ hφ, vcIndF_pos N φ ((vc_iso_realize e φ).1 hφ)]
      · rw [vcIndF_neg M φ hφ, vcIndF_neg N φ (fun h' => hφ ((vc_iso_realize e φ).2 h'))])

def vcK {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set (L.Sentence → ℕ) :=
  (⋂ φ : L.Sentence, {f | f φ = 0 ∨ f φ = 1}) ∩
  (⋂ φ : L.Sentence, {f | φ ∈ T → f φ = 1}) ∩
  (⋂ φ : L.Sentence, {f | f φ = 1 ∨ f φ.not = 1}) ∩
  (⋂ F : Finset L.Sentence,
    {f | (∀ i : F, f i = 1) → Theory.IsSatisfiable (F : Set L.Sentence)})

theorem vc_closed1 {L : FirstOrder.Language.{0, 0}} (φ : L.Sentence) (p : ℕ → Prop) :
    IsClosed {f : L.Sentence → ℕ | p (f φ)} :=
  IsClosed.preimage (continuous_apply φ : Continuous fun f : L.Sentence → ℕ => f φ)
    (isClosed_discrete {n : ℕ | p n})

theorem vc_closedF {L : FirstOrder.Language.{0, 0}} (F : Finset L.Sentence)
    (P : (F → ℕ) → Prop) : IsClosed {f : L.Sentence → ℕ | P (fun i => f i)} := by
  have hc : Continuous fun f : L.Sentence → ℕ => fun i : F => f i :=
    continuous_pi fun i => continuous_apply _
  exact IsClosed.preimage hc (isClosed_discrete {g : F → ℕ | P g})

theorem vc_isClosed {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : IsClosed (vcK T) := by
  unfold vcK
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · exact isClosed_iInter fun φ => vc_closed1 φ (fun n => n = 0 ∨ n = 1)
  · exact isClosed_iInter fun φ => vc_closed1 φ (fun n => φ ∈ T → n = 1)
  · refine isClosed_iInter fun φ => ?_
    have h := IsClosed.union (vc_closed1 φ (fun n => n = 1)) (vc_closed1 φ.not (fun n => n = 1))
    exact h
  · exact isClosed_iInter fun F =>
      vc_closedF F (fun g => (∀ i, g i = 1) → Theory.IsSatisfiable (F : Set L.Sentence))

theorem vc_ind_mem {L : FirstOrder.Language.{0, 0}} {T : L.Theory}
    (q : CountableModelClasses T) : vcInd q ∈ vcK T := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep q
  have hv : ∀ φ : L.Sentence,
      vcInd (Quot.mk (CountableModelIsoRel T) M) φ = vcIndF M φ := fun φ => rfl
  have hv1 : ∀ φ : L.Sentence,
      vcInd (Quot.mk (CountableModelIsoRel T) M) φ = 1 ↔ (M.1 : Type) ⊨ φ := by
    intro φ
    rw [hv]
    exact vcIndF_one M φ
  simp only [vcK, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro φ
    rw [hv]
    exact vcIndF_01 M φ
  · intro φ hφ
    exact (hv1 φ).2 (vc_realize_of_model (inferInstance : (M.1 : Type) ⊨ T) hφ)
  · intro φ
    by_cases h : (M.1 : Type) ⊨ φ
    · exact Or.inl ((hv1 φ).2 h)
    · exact Or.inr ((hv1 φ.not).2 ((vc_realize_not φ).2 h))
  · intro F hF
    exact vc_sat_of_model (M := (M.1 : Type)) fun φ hφ => (hv1 φ).1 (hF ⟨φ, hφ⟩)

theorem vc_countable_model_exists {L : FirstOrder.Language.{0, 0}} [Countable L.Symbols]
    {U : L.Theory} (h : U.IsSatisfiable) :
    ∃ M : Theory.ModelType.{0, 0, 0} U, Countable M := by
  obtain ⟨N⟩ := h
  by_cases hfin : Finite N
  · exact ⟨N, @Finite.to_countable _ hfin⟩
  · have hInf : Infinite N := not_finite_iff_infinite.1 hfin
    have hinf : ∃ M : Theory.ModelType.{0, 0, 0} U, Infinite M := ⟨N, hInf⟩
    have h2 : Cardinal.lift.{0} L.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) := by
      first
      | (rw [Cardinal.lift_id, Cardinal.lift_id]; exact vc_card_le L)
      | simpa using vc_card_le L
    have hex : ∃ M : Theory.ModelType.{0, 0, 0} U, #M = ℵ₀ := by
      first
      | exact Theory.exists_model_card_eq U hinf ℵ₀ le_rfl h2
      | exact Theory.exists_model_card_eq hinf ℵ₀ le_rfl h2
      | exact U.exists_model_card_eq hinf ℵ₀ le_rfl h2
    obtain ⟨M, hM⟩ := hex
    exact ⟨M, Cardinal.mk_le_aleph0_iff.1 hM.le⟩

theorem vc_mem_range {L : FirstOrder.Language.{0, 0}} [Countable L.Symbols] {T : L.Theory}
    {f : L.Sentence → ℕ} (hf : f ∈ vcK T) :
    ∃ q : CountableModelClasses T, vcInd q = f := by
  simp only [vcK, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq] at hf
  obtain ⟨⟨⟨h01, hT⟩, hcompl⟩, hsat⟩ := hf
  let U : L.Theory := {φ | f φ = 1}
  have hU : U.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    exact hsat F (fun i => hF (Finset.mem_coe.2 i.2))
  obtain ⟨N, hNc⟩ := vc_countable_model_exists hU
  have hNU : (N : Type) ⊨ U := inferInstance
  have hNT : (N : Type) ⊨ T :=
    vc_model_of_forall fun φ hφ => vc_realize_of_model hNU (φ := φ) (hT φ hφ)
  have key : ∀ φ : L.Sentence, ((N : Type) ⊨ φ) ↔ f φ = 1 := by
    intro φ
    constructor
    · intro h
      by_contra hne
      rcases hcompl φ with h1 | h1
      · exact hne h1
      · exact (vc_realize_not φ).1 (vc_realize_of_model hNU (φ := φ.not) h1) h
    · intro h
      exact vc_realize_of_model hNU (φ := φ) h
  let N' : CountableModel T :=
    haveI := hNT
    ⟨Theory.ModelType.of T (N : Type), hNc⟩
  refine ⟨Quot.mk (CountableModelIsoRel T) N', ?_⟩
  funext φ
  show vcIndF N' φ = f φ
  by_cases h : (N : Type) ⊨ φ
  · rw [vcIndF_pos N' φ h, (key φ).1 h]
  · rw [vcIndF_neg N' φ h]
    rcases h01 φ with h0 | h1
    · exact h0.symm
    · exact absurd ((key φ).2 h1) h

theorem vc_lower (hyp : Hypothesis) (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols]
    (T : L.Theory) (hT : ¬ #(CountableModelClasses T) ≤ ℵ₀) :
    𝔠 ≤ #(CountableModelClasses T) := by
  haveI : Countable L.Sentence := Cardinal.mk_le_aleph0_iff.1 (vc_card_sentence_le L)
  haveI : PolishSpace (L.Sentence → ℕ) := by
    first
    | infer_instance
    | exact PolishSpace.pi_countable
  have hK : vcK T = Set.range (vcInd (T := T)) := by
    ext f
    constructor
    · intro hf
      obtain ⟨q, hq⟩ := vc_mem_range hf
      exact ⟨q, hq⟩
    · rintro ⟨q, rfl⟩
      exact vc_ind_mem q
  by_cases hc : (Set.range (vcInd (T := T))).Countable
  · rcases isEmpty_or_nonempty (CountableModelClasses T) with hE | hne
    · exfalso
      apply hT
      rw [Cardinal.mk_eq_zero]
      first
      | exact zero_le
      | exact zero_le _
      | exact bot_le
    have c : CountableModelClasses T := Classical.choice hne
    let S : Set L.Theory := Set.range (fun M : CountableModel T => L.completeTheory (M.1 : Type))
    have hS : ∀ M : CountableModel T, L.completeTheory (M.1 : Type) ∈ S :=
      fun M => Set.mem_range_self M
    have hSc : S.Countable := by
      have hsub : S ⊆ (fun f : L.Sentence → ℕ => ({φ | f φ = 1} : L.Theory)) ''
          Set.range (vcInd (T := T)) := by
        rintro _ ⟨M, rfl⟩
        refine ⟨vcInd (Quot.mk (CountableModelIsoRel T) M), Set.mem_range_self _, ?_⟩
        ext φ
        exact vcIndF_one M φ
      exact Set.Countable.mono hsub (hc.image _)
    have hex : ∃ U : S, ¬ #(CountableModelClasses (U : L.Theory)) ≤ ℵ₀ := by
      by_contra hall
      push_neg at hall
      haveI : Countable S := hSc.to_subtype
      haveI : ∀ U : S, Countable (CountableModelClasses (U : L.Theory)) :=
        fun U => Cardinal.mk_le_aleph0_iff.1 (hall U)
      haveI : Countable (CountableModelClasses T) := (vc_surj c S hS).countable
      exact hT Cardinal.mk_le_aleph0
    obtain ⟨⟨_, ⟨M, rfl⟩⟩, hU⟩ := hex
    have hcomp := vc_complete_isComplete (L := L) (M.1 : Type)
    have heq := (hyp L _ hcomp).resolve_left hU
    have hsub : T ⊆ L.completeTheory (M.1 : Type) := fun φ hφ =>
      show (M.1 : Type) ⊨ φ from vc_realize_of_model (inferInstance : (M.1 : Type) ⊨ T) hφ
    exact heq.symm.le.trans (vc_card_mono hsub)
  · rw [← hK] at hc
    obtain ⟨f0, hrange, -, hinj⟩ := (vc_isClosed T).exists_nat_bool_injection_of_not_countable hc
    have hpre : ∀ x, ∃ q, vcInd q = f0 x := fun x => vc_mem_range (hrange (Set.mem_range_self x))
    choose h hh using hpre
    have hinj2 : Function.Injective h := fun x y hxy => hinj (by rw [← hh x, ← hh y, hxy])
    have hle : Cardinal.lift.{1} #(ℕ → Bool) ≤ Cardinal.lift.{0} #(CountableModelClasses T) := by
      first
      | exact Cardinal.lift_mk_le'.2 ⟨⟨h, hinj2⟩⟩
      | exact Cardinal.lift_mk_le_lift_mk_of_injective hinj2
    have hcard : #(ℕ → Bool) = 𝔠 := by
      first
      | (rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0])
      | simp
      | (rw [Cardinal.mk_arrow]; simp)
    first
    | (rw [hcard, Cardinal.lift_continuum, Cardinal.lift_uzero] at hle; exact hle)
    | simpa [hcard] using hle

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro L _ T
  by_cases h : #(CountableModelClasses T) ≤ ℵ₀
  · exact Or.inl h
  · exact Or.inr (le_antisymm (vc_upper hyp L T) (vc_lower hyp L T h))

theorem reverse : Result → Hypothesis := by
  intro h
  unfold Hypothesis
  intro L _ T _
  exact h L T
