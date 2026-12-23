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

/-- Vaught's dichotomy for arbitrary (not necessarily complete or consistent) theories in a
countable language: the number of countable models up to isomorphism is either at most
countable or exactly the continuum. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
    Cardinal.mk (CountableModelClasses T) = Cardinal.continuum

-- @@ Proof
open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language.{0, 0}}

instance countable_sentence [Countable L.Symbols] : Countable L.Sentence := by
  have h1 : Cardinal.mk Empty ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have h2 : L.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have h : Cardinal.mk (Σ n, L.BoundedFormula Empty n) ≤ Cardinal.aleph0 := by
    first
    | exact BoundedFormula.card_le.trans (max_le le_rfl ((add_le_add
        (Cardinal.lift_le_aleph0.2 h1) (Cardinal.lift_le_aleph0.2 h2)).trans_eq
        Cardinal.aleph0_add_aleph0))
    | exact BoundedFormula.card_le.trans (max_le le_rfl ((add_le_add h1 h2).trans_eq
        Cardinal.aleph0_add_aleph0))
  have : Countable (Σ n, L.BoundedFormula Empty n) := Cardinal.mk_le_aleph0_iff.1 h
  exact Function.Injective.countable
    (f := fun φ : L.Sentence => (⟨0, φ⟩ : Σ n, L.BoundedFormula Empty n))
    (fun a b hab => by
      have hab' : (⟨0, a⟩ : Σ n, L.BoundedFormula Empty n) = ⟨0, b⟩ := hab
      first
      | exact eq_of_heq (Sigma.mk.inj hab').2
      | simpa using hab')

theorem realize_iff_of_equiv {M N : Type} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (φ : L.Sentence) : M ⊨ φ ↔ N ⊨ φ := by
  first
  | exact StrongHomClass.realize_sentence e φ
  | exact FirstOrder.Language.Equiv.realize_sentence e φ

theorem realize_of_model_mem {T : L.Theory} {M : Type} [L.Structure M] (h : M ⊨ T)
    {φ : L.Sentence} (hφ : φ ∈ T) : M ⊨ φ := by
  have := h
  first
  | exact Theory.realize_sentence_of_mem T hφ
  | exact Theory.realize_sentence_of_mem hφ

open Classical in
def pattern (M : Type) [L.Structure M] (φ : L.Sentence) : ℕ := if M ⊨ φ then 1 else 0

def sel (f : L.Sentence → ℕ) (φ : L.Sentence) : L.Sentence :=
  if f φ = 1 then φ else BoundedFormula.not φ

def Tf (T : L.Theory) (f : L.Sentence → ℕ) : L.Theory := T ∪ Set.range (sel f)

theorem pattern_le (M : Type) [L.Structure M] (φ : L.Sentence) : pattern (L := L) M φ ≤ 1 := by
  unfold pattern
  split <;> omega

theorem pattern_congr {M N : Type} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    pattern (L := L) M = pattern (L := L) N := by
  funext φ
  unfold pattern
  have := realize_iff_of_equiv e φ
  by_cases hM : M ⊨ φ
  · rw [if_pos hM, if_pos (this.1 hM)]
  · rw [if_neg hM, if_neg (fun hN => hM (this.2 hN))]

theorem pattern_eq_of_model {T : L.Theory} {f : L.Sentence → ℕ} (M : Type) [L.Structure M]
    (h : M ⊨ Tf T f) (hf : ∀ φ, f φ ≤ 1) : pattern (L := L) M = f := by
  funext φ
  have h1 : M ⊨ sel f φ := realize_of_model_mem h (Set.mem_union_right _ (Set.mem_range_self φ))
  have h2 := hf φ
  unfold pattern
  unfold sel at h1
  by_cases hφ : f φ = 1
  · rw [if_pos hφ] at h1
    rw [if_pos h1, hφ]
  · rw [if_neg hφ, Sentence.realize_not] at h1
    rw [if_neg h1]
    omega

theorem model_Tf_pattern {T : L.Theory} (M : Type) [L.Structure M] (h : M ⊨ T) :
    M ⊨ Tf T (pattern (L := L) M) := by
  refine ⟨fun ψ hψ => ?_⟩
  rcases (hψ : ψ ∈ T ∪ Set.range (sel (pattern (L := L) M))) with hψ | ⟨φ, rfl⟩
  · exact realize_of_model_mem h hψ
  · by_cases hφ : M ⊨ φ
    · simp [sel, pattern, hφ]
    · simp [sel, pattern, hφ, Sentence.realize_not]

theorem Tf_complete {T : L.Theory} {f : L.Sentence → ℕ} (h : (Tf T f).IsSatisfiable) :
    (Tf T f).IsComplete := by
  refine ⟨h, fun φ => ?_⟩
  by_cases hf : f φ = 1
  · left
    exact Theory.models_sentence_of_mem (Set.mem_union_right _ ⟨φ, by simp [sel, hf]⟩)
  · right
    exact Theory.models_sentence_of_mem (Set.mem_union_right _ ⟨φ, by simp [sel, hf]⟩)

theorem iso_equivalence (T : L.Theory) : Equivalence (CountableModelIsoRel T) := by
  refine ⟨fun M => ?_, fun {M N} h => ?_, fun {M N P} h h' => ?_⟩
  · exact ⟨FirstOrder.Language.Equiv.refl L _⟩
  · obtain ⟨e⟩ := (h : Nonempty (M.1 ≃[L] N.1))
    exact ⟨e.symm⟩
  · obtain ⟨e⟩ := (h : Nonempty (M.1 ≃[L] N.1))
    obtain ⟨e'⟩ := (h' : Nonempty (N.1 ≃[L] P.1))
    exact ⟨e'.comp e⟩

def patQ (T : L.Theory) : CountableModelClasses T → (L.Sentence → ℕ) :=
  Quot.lift (fun M : CountableModel T => pattern (L := L) M.1)
    (fun M N h => by
      obtain ⟨e⟩ := (h : Nonempty (M.1 ≃[L] N.1))
      exact pattern_congr e)

def toT {T : L.Theory} {f : L.Sentence → ℕ} (N : CountableModel (Tf T f)) : CountableModel T :=
  haveI : N.1 ⊨ T := ⟨fun _ hφ => realize_of_model_mem N.1.is_model (Set.mem_union_left _ hφ)⟩
  ⟨Theory.ModelType.of T N.1, N.2⟩

def toTf {T : L.Theory} (M : CountableModel T) : CountableModel (Tf T (pattern (L := L) M.1)) :=
  haveI : M.1 ⊨ Tf T (pattern (L := L) M.1) := model_Tf_pattern M.1 M.1.is_model
  ⟨Theory.ModelType.of _ M.1, M.2⟩

def incl (T : L.Theory) (f : L.Sentence → ℕ) :
    CountableModelClasses (Tf T f) → CountableModelClasses T :=
  Quot.lift (fun N => Quot.mk _ (toT N)) (fun N N' h => Quot.sound (by
    obtain ⟨e⟩ := (h : Nonempty (N.1 ≃[L] N'.1))
    exact ⟨e⟩))

theorem incl_injective (T : L.Theory) (f : L.Sentence → ℕ) : Function.Injective (incl T f) := by
  intro a b h
  obtain ⟨a, rfl⟩ := Quot.exists_rep a
  obtain ⟨b, rfl⟩ := Quot.exists_rep b
  have h0 : (Quot.mk (CountableModelIsoRel T) (toT a)) = Quot.mk _ (toT b) := h
  have h' : CountableModelIsoRel T (toT a) (toT b) := by
    first
    | exact (iso_equivalence T).eqvGen_iff.1 (Quot.eqvGen_exact h0)
    | exact (iso_equivalence T).eqvGen_iff.1 (Quot.exact _ h0)
    | exact @Quotient.exact _ ⟨_, iso_equivalence T⟩ _ _ h0
  obtain ⟨e⟩ := (h' : Nonempty _)
  exact Quot.sound (show Nonempty _ from ⟨e⟩)

theorem incl_surj (T : L.Theory) (c : CountableModelClasses T) :
    ∃ d : CountableModelClasses (Tf T (patQ T c)), incl T (patQ T c) d = c := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep c
  exact ⟨Quot.mk _ (toTf M), Quot.sound ⟨FirstOrder.Language.Equiv.refl L _⟩⟩

theorem patQ_le (T : L.Theory) (c : CountableModelClasses T) (φ : L.Sentence) :
    patQ T c φ ≤ 1 := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep c
  exact pattern_le (L := L) M.1 φ

theorem patQ_incl (T : L.Theory) (f : L.Sentence → ℕ) (hf : ∀ φ, f φ ≤ 1)
    (d : CountableModelClasses (Tf T f)) : patQ T (incl T f d) = f := by
  obtain ⟨N, rfl⟩ := Quot.exists_rep d
  exact pattern_eq_of_model (T := T) N.1 N.1.is_model hf

theorem sat_of_class {T' : L.Theory} (d : CountableModelClasses T') : T'.IsSatisfiable := by
  obtain ⟨N, -⟩ := Quot.exists_rep d
  first
  | exact ⟨N.1⟩
  | exact ⟨Theory.ModelType.of T' N.1⟩

theorem exists_countable_model [Countable L.Symbols] {T' : L.Theory} (h : T'.IsSatisfiable) :
    Nonempty (CountableModel T') := by
  obtain ⟨M⟩ := h
  by_cases hM : Finite M
  · exact ⟨⟨M, @Finite.to_countable _ hM⟩⟩
  · have : Infinite M := not_finite_iff_infinite.1 hM
    have h2 : Cardinal.lift.{0} L.card ≤ Cardinal.lift.{0} Cardinal.aleph0.{0} :=
      Cardinal.lift_le.2 Cardinal.mk_le_aleph0
    obtain ⟨N, hN⟩ : ∃ N : Theory.ModelType.{0, 0, 0} T', Cardinal.mk N = Cardinal.aleph0 := by
      first
      | exact Theory.exists_model_card_eq ⟨M, inferInstance⟩ Cardinal.aleph0 le_rfl h2
      | exact Theory.exists_model_card_eq T' ⟨M, inferInstance⟩ Cardinal.aleph0 le_rfl h2
    exact ⟨⟨N, Cardinal.mk_le_aleph0_iff.1 hN.le⟩⟩

def cm [Countable L.Symbols] {T' : L.Theory} (h : T'.IsSatisfiable) : CountableModel T' :=
  Classical.choice (exists_countable_model h)

theorem isOpen_eval_eq (φ : L.Sentence) (n : ℕ) :
    IsOpen {h : L.Sentence → ℕ | h φ = n} := by
  have he : {h : L.Sentence → ℕ | h φ = n} =
      (fun p : L.Sentence → ℕ => p φ) ⁻¹' ({n} : Set ℕ) := by
    ext h
    simp
  rw [he]
  exact (isOpen_discrete ({n} : Set ℕ)).preimage (continuous_apply φ)

theorem isClosed_eval_le (φ : L.Sentence) :
    IsClosed {h : L.Sentence → ℕ | h φ ≤ 1} := by
  have he : {h : L.Sentence → ℕ | h φ ≤ 1} =
      (fun p : L.Sentence → ℕ => p φ) ⁻¹' ({n : ℕ | n ≤ 1} : Set ℕ) := by
    ext h
    simp
  rw [he]
  exact (isClosed_discrete ({n : ℕ | n ≤ 1} : Set ℕ)).preimage (continuous_apply φ)

theorem isOpen_mem_Tf (T : L.Theory) (ψ : L.Sentence) :
    IsOpen {g : L.Sentence → ℕ | ψ ∈ Tf T g} := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  rcases (hg : ψ ∈ T ∪ Set.range (sel g)) with hg | hg
  · refine ⟨Set.univ, fun h _ => ?_, isOpen_univ, Set.mem_univ _⟩
    exact (Set.mem_union_left _ hg : ψ ∈ T ∪ Set.range (sel h))
  · obtain ⟨φ, hφ⟩ := hg
    refine ⟨{h | h φ = g φ}, fun h hh => ?_, isOpen_eval_eq φ (g φ), rfl⟩
    have hh' : h φ = g φ := hh
    have hs : sel h φ = ψ := by
      rw [← hφ]
      unfold sel
      rw [hh']
    exact (Set.mem_union_right _ ⟨φ, hs⟩ : ψ ∈ T ∪ Set.range (sel h))

theorem isClosed_sat (T : L.Theory) :
    IsClosed {f : L.Sentence → ℕ | (Tf T f).IsSatisfiable} := by
  refine isClosed_of_closure_subset fun f hf => ?_
  show (Tf T f).IsSatisfiable
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro T0 hT0
  have hU : IsOpen {g : L.Sentence → ℕ | ∀ ψ ∈ T0, ψ ∈ Tf T g} := by
    have he : {g : L.Sentence → ℕ | ∀ ψ ∈ T0, ψ ∈ Tf T g} = ⋂ ψ ∈ T0, {g | ψ ∈ Tf T g} := by
      ext g
      simp
    rw [he]
    exact isOpen_biInter_finset fun ψ _ => isOpen_mem_Tf T ψ
  obtain ⟨g, hgU, hg⟩ := mem_closure_iff.1 hf _ hU
    (show ∀ ψ ∈ T0, ψ ∈ Tf T f from fun ψ hψ => hT0 (Finset.mem_coe.2 hψ))
  have hgU' : ∀ ψ ∈ T0, ψ ∈ Tf T g := hgU
  exact (show (Tf T g).IsSatisfiable from hg).mono
    (fun ψ hψ => hgU' ψ (Finset.mem_coe.1 hψ))

def Dset (T : L.Theory) : Set (L.Sentence → ℕ) :=
  {f | (∀ φ, f φ ≤ 1) ∧ (Tf T f).IsSatisfiable}

theorem mem_Dset {T : L.Theory} {f : L.Sentence → ℕ} :
    f ∈ Dset T ↔ (∀ φ, f φ ≤ 1) ∧ (Tf T f).IsSatisfiable := Iff.rfl

theorem isClosed_Dset (T : L.Theory) : IsClosed (Dset T) := by
  have h1 : IsClosed {f : L.Sentence → ℕ | ∀ φ, f φ ≤ 1} := by
    have he : {f : L.Sentence → ℕ | ∀ φ, f φ ≤ 1} = ⋂ φ, {f | f φ ≤ 1} := by
      ext
      simp
    rw [he]
    exact isClosed_iInter fun φ => isClosed_eval_le φ
  have he2 : Dset T = {f : L.Sentence → ℕ | ∀ φ, f φ ≤ 1} ∩
      {f : L.Sentence → ℕ | (Tf T f).IsSatisfiable} := rfl
  rw [he2]
  exact h1.inter (isClosed_sat T)

theorem main : Hypothesis → Result := by
  intro hH L _ T
  have hY : ∀ f ∈ Dset T, Cardinal.mk (CountableModelClasses (Tf T f)) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses (Tf T f)) = Cardinal.continuum :=
    fun f hf => hH L (Tf T f) (Tf_complete (mem_Dset.1 hf).2)
  have hYle : ∀ f ∈ Dset T,
      Cardinal.mk (CountableModelClasses (Tf T f)) ≤ Cardinal.continuum := by
    intro f hf
    rcases hY f hf with h | h
    · exact h.trans Cardinal.aleph0_le_continuum
    · exact h.le
  have hsat : ∀ c : CountableModelClasses T, patQ T c ∈ Dset T := by
    intro c
    obtain ⟨d, -⟩ := incl_surj T c
    exact ⟨patQ_le T c, sat_of_class d⟩
  let Φ : CountableModelClasses T →
      Σ f : ULift.{1} (Dset T), CountableModelClasses (Tf T f.down.1) :=
    fun c => ⟨ULift.up ⟨patQ T c, hsat c⟩, Classical.choose (incl_surj T c)⟩
  let Ψ : (Σ f : ULift.{1} (Dset T), CountableModelClasses (Tf T f.down.1)) →
      CountableModelClasses T :=
    fun x => incl T x.1.down.1 x.2
  have hΨΦ : Function.LeftInverse Ψ Φ := fun c => Classical.choose_spec (incl_surj T c)
  have hle : Cardinal.mk (CountableModelClasses T) ≤
      Cardinal.mk (Σ f : ULift.{1} (Dset T), CountableModelClasses (Tf T f.down.1)) :=
    Cardinal.mk_le_of_injective hΨΦ.injective
  have hDle : Cardinal.mk (Dset T) ≤ Cardinal.continuum := by
    refine (Cardinal.mk_set_le (Dset T)).trans ?_
    rw [← Cardinal.power_def, Cardinal.mk_nat, ← Cardinal.aleph0_power_aleph0]
    exact Cardinal.power_le_power_left Cardinal.aleph0_ne_zero Cardinal.mk_le_aleph0
  by_cases hA : (Dset T).Countable ∧
      ∀ f ∈ Dset T, Cardinal.mk (CountableModelClasses (Tf T f)) ≤ Cardinal.aleph0
  · left
    haveI : Countable (Dset T) := hA.1.to_subtype
    haveI : ∀ f : ULift.{1} (Dset T), Countable (CountableModelClasses (Tf T f.down.1)) :=
      fun f => Cardinal.mk_le_aleph0_iff.1 (hA.2 f.down.1 f.down.2)
    exact hle.trans Cardinal.mk_le_aleph0
  · right
    apply le_antisymm
    · refine hle.trans ?_
      have hsig : Cardinal.mk (Σ f : ULift.{1} (Dset T), CountableModelClasses (Tf T f.down.1))
          ≤ Cardinal.mk (ULift.{1} (Dset T)) * Cardinal.continuum.{1} := by
        calc Cardinal.mk (Σ f : ULift.{1} (Dset T), CountableModelClasses (Tf T f.down.1))
            = Cardinal.sum (fun f : ULift.{1} (Dset T) =>
                Cardinal.mk (CountableModelClasses (Tf T f.down.1))) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : ULift.{1} (Dset T) => Cardinal.continuum.{1}) :=
                Cardinal.sum_le_sum _ _ (fun f => hYle f.down.1 f.down.2)
          _ = Cardinal.mk (ULift.{1} (Dset T)) * Cardinal.continuum.{1} :=
                Cardinal.sum_const' _ _
      refine hsig.trans ?_
      rw [Cardinal.mk_uLift]
      calc Cardinal.lift.{1} (Cardinal.mk (Dset T)) * Cardinal.continuum.{1}
          ≤ Cardinal.continuum.{1} * Cardinal.continuum.{1} :=
            mul_le_mul' ((Cardinal.lift_le.2 hDle).trans_eq Cardinal.lift_continuum) le_rfl
        _ = Cardinal.continuum.{1} := Cardinal.continuum_mul_self
    · by_cases hDc : (Dset T).Countable
      · obtain ⟨f, hf, hnot⟩ : ∃ f ∈ Dset T,
            ¬ Cardinal.mk (CountableModelClasses (Tf T f)) ≤ Cardinal.aleph0 := by
          by_contra hc
          push_neg at hc
          exact hA ⟨hDc, hc⟩
        have heq : Cardinal.mk (CountableModelClasses (Tf T f)) = Cardinal.continuum :=
          (hY f hf).resolve_left hnot
        calc Cardinal.continuum = Cardinal.mk (CountableModelClasses (Tf T f)) := heq.symm
          _ ≤ Cardinal.mk (CountableModelClasses T) :=
            Cardinal.mk_le_of_injective (incl_injective T f)
      · obtain ⟨g, hgD, -, hginj⟩ :=
          (isClosed_Dset T).exists_nat_bool_injection_of_not_countable hDc
        have hk : Function.Injective (fun x : ℕ → Bool =>
            incl T (g x) (Quot.mk _ (cm (mem_Dset.1 (hgD ⟨x, rfl⟩)).2))) := by
          intro x y hxy
          apply hginj
          have h1 := patQ_incl T (g x) (mem_Dset.1 (hgD ⟨x, rfl⟩)).1
            (Quot.mk _ (cm (mem_Dset.1 (hgD ⟨x, rfl⟩)).2))
          have h2 := patQ_incl T (g y) (mem_Dset.1 (hgD ⟨y, rfl⟩)).1
            (Quot.mk _ (cm (mem_Dset.1 (hgD ⟨y, rfl⟩)).2))
          exact h1.symm.trans ((congrArg (patQ T) hxy).trans h2)
        have h3 := Cardinal.lift_mk_le_lift_mk_of_injective hk
        have h4 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
          rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
        rw [h4, Cardinal.lift_continuum, Cardinal.lift_uzero] at h3
        exact h3

theorem reverse : Result → Hypothesis := by
  intro h L _ T _
  exact h L T
