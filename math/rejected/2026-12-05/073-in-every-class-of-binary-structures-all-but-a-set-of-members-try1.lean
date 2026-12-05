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
/-- `chainTops S n`: the members of `S` at the top of a chain
`A 0 -> A 1 -> ... -> A n` of elementary embeddings between members of `S`,
consecutive members being distinct. -/
def chainTops (S : Set BinStr) : ℕ → Set BinStr
  | 0 => S
  | n + 1 => {B | B ∈ S ∧ ∃ A ∈ chainTops S n, A ≠ B ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)}

/-- For every class `S` and every `n`, only set-many members of `S` fail to top
such a chain of length `n`. -/
def Result : Prop :=
  ∀ (S : Set BinStr) (n : ℕ), Small.{0} ↥(S \ chainTops S n)

-- @@ Proof
lemma small_of_forall_not_mem (s : Set BinStr) (h : ∀ x, x ∉ s) : Small.{0} ↥s := by
  haveI : IsEmpty ↥s := ⟨fun x => h x.1 x.2⟩
  exact ⟨⟨PEmpty, ⟨Equiv.equivPEmpty _⟩⟩⟩

lemma mem_chainTops_succ (S : Set BinStr) (n : ℕ) (B : BinStr) :
    B ∈ chainTops S (n + 1) ↔ B ∈ S ∧ ∃ A ∈ chainTops S n, A ≠ B ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) :=
  Iff.rfl

theorem main : Hypothesis → Result := by
  intro hyp S n
  induction n with
  | zero =>
    apply small_of_forall_not_mem
    intro x hx
    have hx' := (Set.mem_diff x).1 hx
    exact hx'.2 hx'.1
  | succ n ih =>
    have hE : Small.{0} ↥((S \ chainTops S (n + 1)) ∩ chainTops S n) := by
      by_contra hns
      obtain ⟨A, hA, B, hB, hAB, hemb⟩ := hyp _ hns
      obtain ⟨hBd, -⟩ := hB
      obtain ⟨-, hAn⟩ := hA
      have hBd' := (Set.mem_diff B).1 hBd
      exact hBd'.2 ((mem_chainTops_succ S n B).2 ⟨hBd'.1, A, hAn, hAB, hemb⟩)
    haveI := ih
    haveI := hE
    have hsub : S \ chainTops S (n + 1) ⊆
        (S \ chainTops S n) ∪ ((S \ chainTops S (n + 1)) ∩ chainTops S n) := by
      intro x hx
      by_cases h : x ∈ chainTops S n
      · exact Set.mem_union_right _ (Set.mem_inter hx h)
      · exact Set.mem_union_left _
          (Set.mem_diff_of_mem ((Set.mem_diff x).1 hx).1 h)
    exact small_subset hsub

theorem reverse : Result → Hypothesis := by
  intro hR S hS
  by_contra hno
  apply hS
  haveI := hR S 1
  have hsub : S ⊆ S \ chainTops S 1 := by
    intro B hB
    refine Set.mem_diff_of_mem hB ?_
    intro hB1
    obtain ⟨-, A, hA, hAB, hemb⟩ := (mem_chainTops_succ S 0 B).1 hB1
    exact hno ⟨A, hA, B, hB, hAB, hemb⟩
  exact small_subset hsub
