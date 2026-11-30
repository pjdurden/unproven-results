-- @@ Hyp
/-- Relation symbols: a single one, of arity two. -/
inductive BinRel : ℕ → Type
  | rel : BinRel 2

/-- The first-order language with one binary relation symbol and no function symbols. -/
def binLang : FirstOrder.Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := BinRel

/-- A set-sized structure carrying one binary relation. -/
structure BinStr : Type 1 where
  carrier : Type
  str : binLang.Structure carrier

instance (A : BinStr) : binLang.Structure A.carrier := A.str

/-- Vopenka's principle: every class of binary-relation structures that is not
set-sized has two distinct members, one of which elementarily embeds in the other. -/
def Hypothesis : Prop :=
  ∀ S : Set BinStr, ¬ Small.{0} (↥S) →
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)

-- @@ Stmt
def Result : Prop :=
  ∀ P : ∀ V : Type, (V → V → Prop) → Prop,
    (∀ (V W : Type) (r : V → V → Prop) (s : W → W → Prop),
      Nonempty (r ↪r s) → P W s → P V r) →
    ∃ (I : Type) (D : I → Type) (F : ∀ i, D i → D i → Prop),
      ∀ (V : Type) (r : V → V → Prop), P V r ↔ ∀ i, ¬ Nonempty (F i ↪r r)

-- @@ Proof
open Cardinal

/-- A type with a binary relation, viewed as a `binLang`-structure. -/
def relStr (V : Type) (r : V → V → Prop) : BinStr where
  carrier := V
  str :=
    { funMap := fun {n} f => Empty.elim f
      RelMap := fun {n} _ xs =>
        match n, xs with
        | 2, xs => r (xs 0) (xs 1)
        | _, _ => False }

def toRelEmb {V W : Type} {r : V → V → Prop} {s : W → W → Prop}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (relStr V r).carrier
      (relStr W s).carrier) : r ↪r s :=
  ⟨⟨fun x => φ x, φ.injective⟩, fun {a b} =>
    (φ.map_rel (BinRel.rel : binLang.Relations 2) ![a, b] : _)⟩

lemma exists_witness (P : ∀ V : Type, (V → V → Prop) → Prop)
    (hP : ∀ (V W : Type) (r : V → V → Prop) (s : W → W → Prop),
      Nonempty (r ↪r s) → P W s → P V r)
    (hfail : ¬ ∃ (I : Type) (D : I → Type) (F : ∀ i, D i → D i → Prop),
      ∀ (V : Type) (r : V → V → Prop), P V r ↔ ∀ i, ¬ Nonempty (F i ↪r r))
    (κ : Cardinal.{0}) :
    ∃ (V : Type) (r : V → V → Prop), ¬ P V r ∧
      ∀ (W : Type) (q : W → W → Prop), ¬ P W q → #W ≤ κ → ¬ Nonempty (q ↪r r) := by
  by_contra hcon
  apply hfail
  refine ⟨Σ s : Set (Quotient.out κ), {q : s → s → Prop // ¬ P s q}, fun i => i.1,
    fun i => i.2.1, fun V r => ⟨fun hPr i he => he.elim fun e => i.2.2 (hP _ _ _ _ ⟨e⟩ hPr),
      fun hall => ?_⟩⟩
  by_contra hnP
  apply hcon
  refine ⟨V, r, hnP, fun W q hq hW hg => ?_⟩
  obtain ⟨g⟩ := hg
  have hW' : #W ≤ #(Quotient.out κ) := by rw [Cardinal.mk_out]; exact hW
  obtain ⟨e⟩ := (Cardinal.le_def W (Quotient.out κ)).1 hW'
  let E : W ≃ Set.range e := Equiv.ofInjective e e.injective
  let iso := RelIso.preimage E.symm q
  have hR : ¬ P (Set.range e) (Order.Preimage E.symm q) :=
    fun h => hq (hP _ _ _ _ ⟨iso.symm.toRelEmbedding⟩ h)
  exact hall ⟨Set.range e, Order.Preimage E.symm q, hR⟩ ⟨iso.toRelEmbedding.trans g⟩

lemma card_bound (f : Cardinal.{0} → Cardinal.{0}) (x : Cardinal.{0}) :
    ∃ M, ∀ μ < x, f μ ≤ M := by
  haveI : Small.{0} (Set.Iio x) := Cardinal.bddAbove_iff_small.mp bddAbove_Iio
  obtain ⟨M, hM⟩ :=
    Cardinal.bddAbove_iff_small.mpr (inferInstance : Small.{0} (f '' Set.Iio x))
  exact ⟨M, fun μ hμ => hM ⟨μ, hμ, rfl⟩⟩

lemma exists_closure_point (f : Cardinal.{0} → Cardinal.{0}) (ν : Cardinal.{0}) :
    ∃ κ, ν ≤ κ ∧ ∀ μ < κ, f μ ≤ κ := by
  choose M hM using card_bound f
  let a : ℕ → Cardinal.{0} := fun n =>
    Nat.rec (motive := fun _ => Cardinal.{0}) ν (fun _ y => max y (M y)) n
  have hb : BddAbove (Set.range a) := Cardinal.bddAbove_iff_small.mpr inferInstance
  refine ⟨⨆ n, a n, le_ciSup hb 0, fun μ hμ => ?_⟩
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hμ
  calc f μ ≤ M (a n) := hM (a n) μ hn
    _ ≤ a (n + 1) := le_max_right (a n) (M (a n))
    _ ≤ ⨆ n, a n := le_ciSup hb (n + 1)

theorem main : Hypothesis → Result := by
  intro hV
  unfold Hypothesis at hV
  unfold Result
  intro P hP
  by_contra hfail
  choose V r hVr using exists_witness P hP hfail
  have hbig : ∀ κ, κ < #(V κ) := by
    intro κ
    by_contra h
    exact (hVr κ).2 (V κ) (r κ) (hVr κ).1 (not_lt.mp h) ⟨RelEmbedding.refl _⟩
  let f : Cardinal.{0} → Cardinal.{0} := fun κ => #(V κ)
  let D : Set Cardinal.{0} := {κ | ∀ μ < κ, f μ ≤ κ}
  let G : Cardinal.{0} → BinStr := fun κ => relStr (V κ) (r κ)
  have hS : ¬ Small.{0} (↥(G '' D)) := by
    intro hsm
    have hD : Small.{0} D := by
      refine small_of_injective
        (f := fun x : D => (⟨G x.1, Set.mem_image_of_mem G x.2⟩ : ↥(G '' D))) ?_
      intro x y hxy
      have hG : G x.1 = G y.1 := congrArg Subtype.val hxy
      have hV' : V x.1 = V y.1 := congrArg BinStr.carrier hG
      have hc : #(V x.1) = #(V y.1) := by rw [hV']
      apply Subtype.ext
      by_contra hne
      have hx : ∀ μ < x.1, f μ ≤ x.1 := x.2
      have hy : ∀ μ < y.1, f μ ≤ y.1 := y.2
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : #(V x.1) ≤ y.1 := hy x.1 h
        rw [hc] at h1
        exact absurd (hbig y.1) (not_lt.mpr h1)
      · have h1 : #(V y.1) ≤ x.1 := hx y.1 h
        rw [← hc] at h1
        exact absurd (hbig x.1) (not_lt.mpr h1)
    obtain ⟨B, hB⟩ := Cardinal.bddAbove_iff_small.mpr hD
    obtain ⟨κ, hκ1, hκ2⟩ := exists_closure_point f (2 ^ B)
    have hκD : κ ∈ D := hκ2
    exact absurd (lt_of_lt_of_le (Cardinal.cantor B) hκ1) (not_lt.mpr (hB hκD))
  obtain ⟨A, hA, B, hB, hne, ⟨φ⟩⟩ := hV (G '' D) hS
  have hA' : ∃ x, x ∈ D ∧ G x = A := hA
  have hB' : ∃ x, x ∈ D ∧ G x = B := hB
  obtain ⟨κ, hκ, rfl⟩ := hA'
  obtain ⟨l, hl, rfl⟩ := hB'
  have hkl : κ ≠ l := fun h => hne (by rw [h])
  have e : r κ ↪r r l := toRelEmb (V := V κ) (W := V l) (r := r κ) (s := r l) φ
  have hκ' : ∀ μ < κ, f μ ≤ κ := hκ
  have hl' : ∀ μ < l, f μ ≤ l := hl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact (hVr l).2 (V κ) (r κ) (hVr κ).1 (hl' κ h) ⟨e⟩
  · have h1 : #(V κ) ≤ #(V l) := Cardinal.mk_le_of_injective e.injective
    have h2 : #(V l) ≤ κ := hκ' l h
    exact absurd (hbig κ) (not_lt.mpr (h1.trans h2))
