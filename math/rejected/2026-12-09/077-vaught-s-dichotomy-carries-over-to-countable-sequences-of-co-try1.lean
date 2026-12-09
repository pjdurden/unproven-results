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
  ∀ (L : ℕ → FirstOrder.Language.{0, 0}) [∀ n, Countable (L n).Symbols]
    (T : ∀ n, (L n).Theory),
    (∀ n, (T n).IsComplete) →
      Cardinal.mk (∀ n, CountableModelClasses (T n)) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (∀ n, CountableModelClasses (T n)) = Cardinal.continuum

-- @@ Proof
lemma mk_ulift_bool (α : Type) [Countable α] [Infinite α] :
    Cardinal.mk (ULift.{1} (α → Bool)) = Cardinal.continuum := by
  have h0 : Cardinal.mk (α → Bool) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_eq_aleph0 α,
      Cardinal.two_power_aleph0]
  rw [Cardinal.mk_uLift, h0, Cardinal.lift_continuum]

lemma key {X : ℕ → Type 1}
    (hX : ∀ n, Cardinal.mk (X n) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (X n) = Cardinal.continuum) :
    Cardinal.mk (∀ n, X n) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (∀ n, X n) = Cardinal.continuum := by
  classical
  by_cases hE : ∃ n, IsEmpty (X n)
  · left
    obtain ⟨n, hn⟩ := hE
    have : IsEmpty (∀ n, X n) := ⟨fun f => hn.false (f n)⟩
    rw [Cardinal.mk_eq_zero]
    first
    | exact zero_le
    | exact zero_le _
    | exact bot_le
    | simp
  have hne : ∀ n, Nonempty (X n) := fun n => not_isEmpty_iff.1 (fun h => hE ⟨n, h⟩)
  let x0 : ∀ n, X n := fun n => Classical.choice (hne n)
  have hle : ∀ n, Cardinal.mk (X n) ≤ Cardinal.continuum := fun n =>
    (hX n).elim (fun h => h.trans Cardinal.aleph0_le_continuum) le_of_eq
  have hU : Cardinal.mk (∀ n, X n) ≤ Cardinal.continuum := by
    have hemb : ∀ n, Nonempty (X n ↪ ULift.{1} (ℕ → Bool)) := by
      intro n
      have h := (hle n).trans_eq (mk_ulift_bool ℕ).symm
      first
      | exact (Cardinal.le_def _ _).1 h
      | exact h
    let e : ∀ n, X n ↪ ULift.{1} (ℕ → Bool) := fun n => Classical.choice (hemb n)
    have hinj : Function.Injective (fun x : (∀ n, X n) =>
        (ULift.up (fun p : ℕ × ℕ => ((e p.1) (x p.1)).down p.2) :
          ULift.{1} (ℕ × ℕ → Bool))) := by
      intro x y hxy
      funext n
      apply (e n).injective
      first
      | apply ULift.ext
      | apply ULift.down_injective
      funext m
      have h1 := congrFun (congrArg ULift.down hxy) (n, m)
      exact h1
    exact (Cardinal.mk_le_of_injective hinj).trans_eq (mk_ulift_bool (ℕ × ℕ))
  by_cases hC : ∃ n, Cardinal.mk (X n) = Cardinal.continuum
  · right
    obtain ⟨n, hn⟩ := hC
    refine le_antisymm hU ?_
    rw [← hn]
    exact Cardinal.mk_le_of_injective (Function.update_injective x0 n)
  by_cases hS : Infinite {n // Nontrivial (X n)}
  · right
    refine le_antisymm hU ?_
    have hp : ∀ n, Nontrivial (X n) → ∃ a b : X n, a ≠ b :=
      fun n hn => @exists_pair_ne (X n) hn
    choose a b hab using hp
    have hinj : Function.Injective (fun f : ULift.{1} ({n // Nontrivial (X n)} → Bool) =>
        (fun n => if h : Nontrivial (X n) then
          (if f.down ⟨n, h⟩ then a n h else b n h) else x0 n : ∀ n, X n)) := by
      intro f g hfg
      first
      | apply ULift.ext
      | apply ULift.down_injective
      funext ⟨n, h⟩
      have h1 := congrFun hfg n
      simp only [dif_pos h] at h1
      cases h2 : f.down ⟨n, h⟩ <;> cases h3 : g.down ⟨n, h⟩
      · rfl
      · simp [h2, h3] at h1
        exact absurd h1.symm (hab n h)
      · simp [h2, h3] at h1
        exact absurd h1 (hab n h)
      · rfl
    have hc := mk_ulift_bool {n // Nontrivial (X n)}
    rw [← hc]
    exact Cardinal.mk_le_of_injective hinj
  · left
    have hC' : ∀ n, Countable (X n) := fun n =>
      Cardinal.mk_le_aleph0_iff.1 ((hX n).resolve_right (fun h => hC ⟨n, h⟩))
    haveI : Finite {n // Nontrivial (X n)} := not_infinite_iff_finite.1 hS
    have hinj : Function.Injective (fun x : (∀ n, X n) =>
        (fun n => x n.1 : ∀ n : {n // Nontrivial (X n)}, X n.1)) := by
      intro x y hxy
      funext n
      by_cases hn : Nontrivial (X n)
      · exact congrFun hxy ⟨n, hn⟩
      · have : Subsingleton (X n) := (not_nontrivial_iff_subsingleton (α := X n)).1 hn
        exact Subsingleton.elim _ _
    exact Cardinal.mk_le_aleph0_iff.2 hinj.countable

theorem main : Hypothesis → Result := by
  intro h
  unfold Result
  intro L hL T hT
  unfold Hypothesis at h
  exact key (X := fun n => CountableModelClasses (T n)) (fun n => h (L n) (T n) (hT n))
