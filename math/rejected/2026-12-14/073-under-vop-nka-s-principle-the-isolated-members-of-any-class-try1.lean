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
/-- `A` elementarily embeds into `B`. -/
def Emb (A B : BinStr) : Prop :=
  Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)

/-- Members of `S` that embed elementarily into no other member, or receive no
elementary embedding from any other member. -/
def Exceptional (S : Set BinStr) : Set BinStr :=
  {A | A ∈ S ∧ ((∀ B ∈ S, A ≠ B → ¬ Emb A B) ∨ (∀ B ∈ S, A ≠ B → ¬ Emb B A))}

def Result : Prop := ∀ S : Set BinStr, Small.{0} ↥(Exceptional S)

-- @@ Proof
theorem mem_exceptional (S : Set BinStr) (A : BinStr) :
    A ∈ Exceptional S ↔
      A ∈ S ∧ ((∀ B ∈ S, A ≠ B → ¬ Emb A B) ∨ (∀ B ∈ S, A ≠ B → ¬ Emb B A)) :=
  Iff.rfl

theorem main : Hypothesis → Result := by
  intro h S
  have h1 : Small.{0} ↥{A : BinStr | A ∈ S ∧ ∀ B ∈ S, A ≠ B → ¬ Emb A B} := by
    by_contra hn
    obtain ⟨A, hA, B, hB, hne, hf⟩ := h _ hn
    obtain ⟨_, hAP⟩ := hA
    obtain ⟨hBS, _⟩ := hB
    exact hAP B hBS hne hf
  have h2 : Small.{0} ↥{A : BinStr | A ∈ S ∧ ∀ B ∈ S, A ≠ B → ¬ Emb B A} := by
    by_contra hn
    obtain ⟨A, hA, B, hB, hne, hf⟩ := h _ hn
    obtain ⟨hAS, _⟩ := hA
    obtain ⟨_, hBQ⟩ := hB
    exact hBQ A hAS (Ne.symm hne) hf
  have hsub : Exceptional S ⊆
      ({A : BinStr | A ∈ S ∧ ∀ B ∈ S, A ≠ B → ¬ Emb A B} ∪
        {A : BinStr | A ∈ S ∧ ∀ B ∈ S, A ≠ B → ¬ Emb B A}) := by
    intro A hA
    rw [mem_exceptional] at hA
    obtain ⟨hAS, hP | hQ⟩ := hA
    · exact Set.mem_union_left _
        (show A ∈ S ∧ (∀ B ∈ S, A ≠ B → ¬ Emb A B) from ⟨hAS, hP⟩)
    · exact Set.mem_union_right _
        (show A ∈ S ∧ (∀ B ∈ S, A ≠ B → ¬ Emb B A) from ⟨hAS, hQ⟩)
  haveI := h1
  haveI := h2
  exact small_subset hsub

theorem reverse : Result → Hypothesis := by
  intro hR S hS
  have hX := hR S
  by_cases hex : ∃ A, A ∈ S ∧ A ∉ Exceptional S
  · obtain ⟨A, hA, hAX⟩ := hex
    have h1 : ¬ ∀ B ∈ S, A ≠ B → ¬ Emb A B := fun hP =>
      hAX ((mem_exceptional S A).2 ⟨hA, Or.inl hP⟩)
    by_contra hc
    apply h1
    intro B hB hne hE
    exact hc ⟨A, hA, B, hB, hne, hE⟩
  · exfalso
    apply hS
    have hsub : S ⊆ Exceptional S := fun A hA => by
      by_contra hAX
      exact hex ⟨A, hA, hAX⟩
    haveI := hX
    exact small_subset hsub
