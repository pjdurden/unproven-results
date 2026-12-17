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
/-- Downward Lowenheim-Skolem property for an arbitrary class of binary-relation
structures: above some cardinal bound, every member receives an elementary embedding
from a strictly smaller member of the class. -/
def Result : Prop :=
  ∀ S : Set BinStr, ∃ κ : Cardinal.{0}, ∀ A ∈ S, κ < Cardinal.mk A.carrier →
    ∃ B ∈ S, Cardinal.mk B.carrier < Cardinal.mk A.carrier ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang B.carrier A.carrier)

-- @@ Proof
/-- A member of `S` that receives no elementary embedding from a strictly smaller member. -/
abbrev IsBad (S : Set BinStr) (A : BinStr) : Prop :=
  A ∈ S ∧ ¬ ∃ B ∈ S, Cardinal.mk B.carrier < Cardinal.mk A.carrier ∧
    Nonempty (FirstOrder.Language.ElementaryEmbedding binLang B.carrier A.carrier)

/-- The cardinals of bad members. -/
def badCards (S : Set BinStr) : Set Cardinal.{0} :=
  {c | ∃ A, IsBad S A ∧ Cardinal.mk A.carrier = c}

theorem badCards_bdd (hV : Hypothesis) (S : Set BinStr) : BddAbove (badCards S) := by
  by_contra hnb
  have pick : ∀ c : badCards S, ∃ A, IsBad S A ∧ Cardinal.mk A.carrier = c.1 :=
    fun c => c.2
  choose g hg using pick
  have hT : ¬ Small.{0} (Set.range g) := by
    intro hs
    have : Small.{0} (Set.range g) := hs
    have hinj : Function.Injective
        (fun c : badCards S => (⟨g c, Set.mem_range_self c⟩ : Set.range g)) := by
      intro c d hcd
      have h1 : g c = g d := congrArg Subtype.val hcd
      apply Subtype.ext
      rw [← (hg c).2, ← (hg d).2, h1]
    have : Small.{0} (badCards S) := small_of_injective hinj
    exact hnb Cardinal.bddAbove_of_small
  obtain ⟨A, ⟨c, rfl⟩, B, ⟨d, rfl⟩, hne, ⟨f⟩⟩ := hV (Set.range g) hT
  have hle : Cardinal.mk (g c).carrier ≤ Cardinal.mk (g d).carrier :=
    Cardinal.mk_le_of_injective f.injective
  have hcd : c ≠ d := by
    intro h
    exact hne (by rw [h])
  have hlt : Cardinal.mk (g c).carrier < Cardinal.mk (g d).carrier := by
    refine lt_of_le_of_ne hle ?_
    intro h
    apply hcd
    apply Subtype.ext
    rw [← (hg c).2, ← (hg d).2]
    exact h
  exact (hg d).1.2 ⟨g c, (hg c).1.1, hlt, ⟨f⟩⟩

theorem main : Hypothesis → Result := by
  intro hV S
  have hC := badCards_bdd hV S
  refine ⟨sSup (badCards S), ?_⟩
  intro A hA hlt
  by_contra hno
  have hbad : IsBad S A := ⟨hA, hno⟩
  have hmem : Cardinal.mk A.carrier ∈ badCards S := ⟨A, hbad, rfl⟩
  exact absurd (le_csSup hC hmem) (not_le.mpr hlt)
