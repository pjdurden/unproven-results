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
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory), T.IsComplete →
    ¬ Countable (CountableModelClasses T) →
    ∀ (Ls : ℕ → FirstOrder.Language.{0, 0}) [∀ i, Countable (Ls i).Symbols]
      (Ts : ∀ i, (Ls i).Theory),
      Nonempty ((∀ i, CountableModelClasses (Ts i)) ↪ CountableModelClasses T)

-- @@ Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

abbrev CodeIdx (L : FirstOrder.Language.{0, 0}) : Type :=
  (ℕ × ℕ) ⊕ (Σ n, L.Functions n × (Fin n → ℕ) × ℕ) ⊕ (Σ n, L.Relations n × (Fin n → ℕ))

theorem countable_functions (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (n : ℕ) :
    Countable (L.Functions n) := by
  have hinj : Function.Injective (fun f : L.Functions n => (Sum.inl ⟨n, f⟩ : L.Symbols)) := by
    intro a b h
    exact sigma_mk_injective (Sum.inl_injective h)
  exact hinj.countable

theorem countable_relations (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (n : ℕ) :
    Countable (L.Relations n) := by
  have hinj : Function.Injective (fun r : L.Relations n => (Sum.inr ⟨n, r⟩ : L.Symbols)) := by
    intro a b h
    exact sigma_mk_injective (Sum.inr_injective h)
  exact hinj.countable

theorem countable_codeIdx (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] :
    Countable (CodeIdx L) := by
  have := countable_functions L
  have := countable_relations L
  infer_instance

def enc {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] (e : ℕ → M) :
    CodeIdx L → Prop
  | Sum.inl (a, b) => e a = e b
  | Sum.inr (Sum.inl ⟨_, f, xs, k⟩) => e k = funMap f (e ∘ xs)
  | Sum.inr (Sum.inr ⟨_, r, xs⟩) => RelMap r (e ∘ xs)

theorem iso_of_enc_eq {L : FirstOrder.Language.{0, 0}} {M N : Type} [L.Structure M]
    [L.Structure N] (eM : ℕ → M) (eN : ℕ → N) (hM : Function.Surjective eM)
    (hN : Function.Surjective eN) (h : enc (L := L) eM = enc (L := L) eN) :
    Nonempty (M ≃[L] N) := by
  have hk : ∀ a b : ℕ, eM a = eM b ↔ eN a = eN b :=
    fun a b => iff_of_eq (congrFun h (Sum.inl (a, b)))
  have hf : ∀ n (f : L.Functions n) (xs : Fin n → ℕ) (k : ℕ),
      eM k = funMap f (eM ∘ xs) ↔ eN k = funMap f (eN ∘ xs) :=
    fun n f xs k => iff_of_eq (congrFun h (Sum.inr (Sum.inl ⟨n, f, xs, k⟩)))
  have hr : ∀ n (r : L.Relations n) (xs : Fin n → ℕ),
      RelMap r (eM ∘ xs) ↔ RelMap r (eN ∘ xs) :=
    fun n r xs => iff_of_eq (congrFun h (Sum.inr (Sum.inr ⟨n, r, xs⟩)))
  obtain ⟨sM, hsM⟩ : ∃ s : M → ℕ, ∀ m, eM (s m) = m :=
    ⟨Function.surjInv hM, Function.surjInv_eq hM⟩
  obtain ⟨sN, hsN⟩ : ∃ s : N → ℕ, ∀ m, eN (s m) = m :=
    ⟨Function.surjInv hN, Function.surjInv_eq hN⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : M → N, ∀ m, φ m = eN (sM m) := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : N → M, ∀ m, ψ m = eM (sN m) := ⟨_, fun _ => rfl⟩
  have hφ : ∀ a, φ (eM a) = eN a := by
    intro a
    rw [hφdef]
    exact (hk (sM (eM a)) a).1 (hsM (eM a))
  have hψ : ∀ a, ψ (eN a) = eM a := by
    intro a
    rw [hψdef]
    exact (hk (sN (eN a)) a).2 (hsN (eN a))
  refine ⟨{ toFun := φ, invFun := ψ, left_inv := ?_, right_inv := ?_,
            map_fun' := ?_, map_rel' := ?_ }⟩
  · intro m
    obtain ⟨a, rfl⟩ := hM m
    rw [hφ, hψ]
  · intro m
    obtain ⟨a, rfl⟩ := hN m
    rw [hψ, hφ]
  · intro n f xs
    show φ (funMap f xs) = funMap f (φ ∘ xs)
    obtain ⟨k, hk'⟩ := hM (funMap f xs)
    have hxs : eM ∘ (sM ∘ xs) = xs := by
      funext i
      exact hsM (xs i)
    have hcomp : φ ∘ xs = eN ∘ (sM ∘ xs) := by
      funext i
      exact hφdef (xs i)
    have key := (hf n f (sM ∘ xs) k).1 (by rw [hxs]; exact hk')
    rw [← hk', hφ, hcomp]
    exact key
  · intro n r xs
    show RelMap r (φ ∘ xs) ↔ RelMap r xs
    have hxs : eM ∘ (sM ∘ xs) = xs := by
      funext i
      exact hsM (xs i)
    have hcomp : φ ∘ xs = eN ∘ (sM ∘ xs) := by
      funext i
      exact hφdef (xs i)
    have key := hr n r (sM ∘ xs)
    rw [hxs] at key
    rw [hcomp]
    exact key.symm

def surjOf {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    ℕ → (M.1 : Type) :=
  haveI : Countable (M.1 : Type) := M.2
  Classical.choose (exists_surjective_nat (M.1 : Type))

theorem surjOf_surj {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (M : CountableModel T) :
    Function.Surjective (surjOf M) := by
  have : Countable (M.1 : Type) := M.2
  exact Classical.choose_spec (exists_surjective_nat (M.1 : Type))

def codeOf {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (q : CountableModelClasses T) :
    CodeIdx L → Prop :=
  enc (L := L) (surjOf (Quot.out q))

theorem codeOf_injective {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Function.Injective (codeOf (T := T)) := by
  intro q₁ q₂ h
  have iso : CountableModelIsoRel T (Quot.out q₁) (Quot.out q₂) :=
    iso_of_enc_eq (surjOf (Quot.out q₁)) (surjOf (Quot.out q₂))
      (surjOf_surj _) (surjOf_surj _) h
  have hq : (Quot.mk (CountableModelIsoRel T) (Quot.out q₁) : CountableModelClasses T)
      = Quot.mk (CountableModelIsoRel T) (Quot.out q₂) := Quot.sound iso
  have e1 : (Quot.mk (CountableModelIsoRel T) (Quot.out q₁) : CountableModelClasses T)
      = q₁ := Quot.out_eq q₁
  have e2 : (Quot.mk (CountableModelIsoRel T) (Quot.out q₂) : CountableModelClasses T)
      = q₂ := Quot.out_eq q₂
  exact e1.symm.trans (hq.trans e2)

theorem classes_embed_setNat {L : FirstOrder.Language.{0, 0}} [Countable L.Symbols]
    (T : L.Theory) :
    ∃ f : CountableModelClasses T → Set ℕ, Function.Injective f := by
  have := countable_codeIdx L
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (CodeIdx L)
  refine ⟨fun q => g '' {x | codeOf q x}, ?_⟩
  intro q₁ q₂ h
  apply codeOf_injective T
  have h' : {x | codeOf q₁ x} = {x | codeOf q₂ x} := (Set.image_injective.2 hg) h
  funext x
  exact propext (Set.ext_iff.1 h' x)

def packSeq (s : ℕ → Set ℕ) : Set ℕ := {m | (Nat.unpair m).2 ∈ s (Nat.unpair m).1}

theorem packSeq_injective : Function.Injective packSeq := by
  intro s t h
  funext i
  ext j
  have := congrArg (fun S : Set ℕ => Nat.pair i j ∈ S) h
  simpa [packSeq, Nat.unpair_pair] using this

theorem main : Hypothesis → Result := by
  intro hyp L hL T hT hunc Ls hLs Ts
  have hemb : ∀ i, ∃ f : CountableModelClasses (Ts i) → Set ℕ, Function.Injective f :=
    fun i => classes_embed_setNat (Ts i)
  choose f hf using hemb
  have hc : Cardinal.mk (CountableModelClasses T) = Cardinal.continuum := by
    rcases hyp L T hT with h | h
    · exact absurd (Cardinal.mk_le_aleph0_iff.1 h) hunc
    · exact h
  have hset : Cardinal.mk (ULift.{1} (Set ℕ)) = Cardinal.mk (CountableModelClasses T) := by
    rw [hc, Cardinal.mk_uLift, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0,
      Cardinal.lift_continuum]
  obtain ⟨e⟩ := Cardinal.eq.1 hset
  refine ⟨⟨fun x => e (ULift.up (packSeq (fun i => f i (x i)))), ?_⟩⟩
  intro x y hxy
  have h1 : packSeq (fun i => f i (x i)) = packSeq (fun i => f i (y i)) :=
    congrArg ULift.down (e.injective hxy)
  have h2 := packSeq_injective h1
  funext i
  exact hf i (congrFun h2 i)
