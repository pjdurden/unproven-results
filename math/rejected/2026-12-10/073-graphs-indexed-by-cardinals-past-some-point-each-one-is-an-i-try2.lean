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
/-- For every sequence of simple graphs indexed by the cardinals (with arbitrary vertex
types), there is a cardinal γ such that every graph with index at least γ is an induced
subgraph of a graph with strictly larger index. -/
def Result : Prop :=
  ∀ (V : Cardinal.{0} → Type) (G : ∀ κ, SimpleGraph (V κ)),
    ∃ γ : Cardinal.{0}, ∀ κ : Cardinal.{0}, γ ≤ κ →
      ∃ μ : Cardinal.{0}, κ < μ ∧ Nonempty (SimpleGraph.Embedding (G κ) (G μ))

-- @@ Proof
def relOf {M : Type} (R : M → M → Prop) : (n : ℕ) → BinRel n → (Fin n → M) → Prop
  | _, BinRel.rel, xs => R (xs 0) (xs 1)

def strOf {M : Type} (R : M → M → Prop) : binLang.Structure M where
  funMap := fun f _ => Empty.elim f
  RelMap := fun {n} r xs => relOf R n r xs

def tagRel {W T : Type} (G : SimpleGraph W) : W ⊕ T → W ⊕ T → Prop
  | Sum.inl a, Sum.inl b => a = b ∨ G.Adj a b
  | _, _ => False

def tagStr (V : Cardinal.{0} → Type) (G : ∀ κ, SimpleGraph (V κ)) (κ : Cardinal.{0}) :
    BinStr where
  carrier := V κ ⊕ κ.out
  str := strOf (tagRel (G κ))

def badSet (V : Cardinal.{0} → Type) (G : ∀ κ, SimpleGraph (V κ)) : Set BinStr :=
  {A | ∃ κ : Cardinal.{0},
    (∀ μ, κ < μ → ¬ Nonempty (SimpleGraph.Embedding (G κ) (G μ))) ∧ A = tagStr V G κ}

lemma tagRel_inl_self {W T : Type} (G : SimpleGraph W) (a : W) :
    tagRel (T := T) G (Sum.inl a) (Sum.inl a) := by
  show a = a ∨ G.Adj a a
  exact Or.inl rfl

lemma inl_of_loop {W T : Type} (G : SimpleGraph W) (z : W ⊕ T) (h : tagRel G z z) :
    ∃ a, z = Sum.inl a := by
  cases z with
  | inl a => exact ⟨a, rfl⟩
  | inr s => exact False.elim h

lemma inr_of_not_loop {W T : Type} (G : SimpleGraph W) (z : W ⊕ T) (h : ¬ tagRel G z z) :
    ∃ s, z = Sum.inr s := by
  cases z with
  | inl a => exact False.elim (h (tagRel_inl_self G a))
  | inr s => exact ⟨s, rfl⟩

lemma tag_rel_iff {V : Cardinal.{0} → Type} {G : ∀ κ, SimpleGraph (V κ)} {κ μ : Cardinal.{0}}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (tagStr V G κ).carrier
      (tagStr V G μ).carrier) (x y : V κ ⊕ κ.out) :
    tagRel (G μ) (φ x) (φ y) ↔ tagRel (G κ) x y :=
  φ.map_rel (BinRel.rel : binLang.Relations 2) ![x, y]

lemma tag_rel_iff' {V : Cardinal.{0} → Type} {G : ∀ κ, SimpleGraph (V κ)} {κ μ : Cardinal.{0}}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (tagStr V G κ).carrier
      (tagStr V G μ).carrier) {x y : V κ ⊕ κ.out} {x' y' : V μ ⊕ μ.out}
    (hx : φ x = x') (hy : φ y = y') :
    tagRel (G μ) x' y' ↔ tagRel (G κ) x y := by
  subst hx
  subst hy
  exact tag_rel_iff φ x y

lemma extract {V : Cardinal.{0} → Type} {G : ∀ κ, SimpleGraph (V κ)} {κ μ : Cardinal.{0}}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (tagStr V G κ).carrier
      (tagStr V G μ).carrier) :
    κ ≤ μ ∧ Nonempty (SimpleGraph.Embedding (G κ) (G μ)) := by
  have hinj : ∀ x y : V κ ⊕ κ.out, φ x = φ y → x = y := fun x y h => φ.injective h
  have htag : ∀ t : κ.out, ∃ s : μ.out, φ (Sum.inr t) = Sum.inr s := by
    intro t
    have h := tag_rel_iff φ (Sum.inr t) (Sum.inr t)
    exact inr_of_not_loop (G μ) (φ (Sum.inr t)) (fun hl => h.mp hl)
  choose f hf using htag
  have hfinj : Function.Injective f := by
    intro t t' h
    have : φ (Sum.inr t) = φ (Sum.inr t') := by rw [hf t, hf t', h]
    exact Sum.inr_injective (hinj _ _ this)
  have hle : κ ≤ μ := by
    have := Cardinal.mk_le_of_injective hfinj
    rwa [Cardinal.mk_out, Cardinal.mk_out] at this
  have hl : ∀ a : V κ, ∃ b : V μ, φ (Sum.inl a) = Sum.inl b := by
    intro a
    have h := tag_rel_iff φ (Sum.inl a) (Sum.inl a)
    exact inl_of_loop (G μ) (φ (Sum.inl a)) (h.mpr (tagRel_inl_self (T := κ.out) (G κ) a))
  choose g hg using hl
  have hginj : Function.Injective g := by
    intro a a' h
    have : φ (Sum.inl a) = φ (Sum.inl a') := by rw [hg a, hg a', h]
    exact Sum.inl_injective (hinj _ _ this)
  have hadj : ∀ a b, (G μ).Adj (g a) (g b) ↔ (G κ).Adj a b := by
    intro a b
    have h := tag_rel_iff' φ (hg a) (hg b)
    have h' : (g a = g b ∨ (G μ).Adj (g a) (g b)) ↔ (a = b ∨ (G κ).Adj a b) := h
    by_cases hab : a = b
    · subst hab
      exact ⟨fun h1 => ((G μ).irrefl h1).elim, fun h1 => ((G κ).irrefl h1).elim⟩
    · have hgab : g a ≠ g b := fun e => hab (hginj e)
      constructor
      · intro h1
        rcases h'.mp (Or.inr h1) with e | e
        · exact absurd e hab
        · exact e
      · intro h1
        rcases h'.mpr (Or.inr h1) with e | e
        · exact absurd e hgab
        · exact e
  exact ⟨hle, ⟨{ toFun := g, inj' := hginj, map_rel_iff' := fun {a b} => hadj a b }⟩⟩

theorem main : Hypothesis → Result := by
  intro hyp V G
  by_contra hcon
  have hbad : ∀ γ : Cardinal.{0}, ∃ κ, γ ≤ κ ∧
      ∀ μ, κ < μ → ¬ Nonempty (SimpleGraph.Embedding (G κ) (G μ)) := by
    intro γ
    by_contra hγ
    apply hcon
    refine ⟨γ, fun κ hκ => ?_⟩
    by_contra hk
    exact hγ ⟨κ, hκ, fun μ hμ hne => hk ⟨μ, hμ, hne⟩⟩
  have hns : ¬ Small.{0} ↥(badSet V G) := by
    intro hs
    obtain ⟨T, ⟨e⟩⟩ := hs.equiv_small
    obtain ⟨c, hc⟩ : ∃ c : Cardinal.{0},
        ∀ t : T, Cardinal.mk (e.symm t).1.carrier ≤ c :=
      ⟨_, Cardinal.le_sum (fun t : T => Cardinal.mk (e.symm t).1.carrier)⟩
    obtain ⟨κ, hκ, hb⟩ := hbad (2 ^ c)
    have hmem : tagStr V G κ ∈ badSet V G := ⟨κ, hb, rfl⟩
    have h1 : Cardinal.mk (tagStr V G κ).carrier ≤ c := by
      have := hc (e ⟨tagStr V G κ, hmem⟩)
      simpa only [Equiv.symm_apply_apply] using this
    have h3 : κ ≤ Cardinal.mk (tagStr V G κ).carrier := by
      have hi : Function.Injective (Sum.inr : κ.out → V κ ⊕ κ.out) := Sum.inr_injective
      have := Cardinal.mk_le_of_injective hi
      rw [Cardinal.mk_out] at this
      exact this
    exact absurd (lt_of_lt_of_le (Cardinal.cantor c) hκ) (not_lt.mpr (h3.trans h1))
  obtain ⟨A, ⟨κ, hκ, rfl⟩, B, ⟨μ, hμ, rfl⟩, hne, ⟨φ⟩⟩ := hyp (badSet V G) hns
  obtain ⟨hle, hemb⟩ := extract φ
  have hkm : κ ≠ μ := fun h => hne (by rw [h])
  exact hκ μ (lt_of_le_of_ne hle hkm) hemb
