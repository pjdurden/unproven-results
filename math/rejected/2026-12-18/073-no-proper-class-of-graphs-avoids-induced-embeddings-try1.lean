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
/-- Every non-small family of directed graphs (types with a binary relation) contains
two distinct indices whose graphs are related by an induced embedding. -/
def Result : Prop :=
  ∀ (ι : Type 1), ¬ Small.{0} ι → ∀ G : ι → (Σ α : Type, α → α → Prop),
    ∃ i j : ι, i ≠ j ∧ ∃ f : (G i).1 → (G j).1, Function.Injective f ∧
      ∀ a b, (G i).2 a b ↔ (G j).2 (f a) (f b)

-- @@ Proof
/-- A graph viewed as a structure for the language with one binary relation. -/
def toBin (X : Σ α : Type, α → α → Prop) : BinStr where
  carrier := X.1
  str :=
    { funMap := fun {_n} f _ => Empty.elim f
      RelMap := fun {_n} r x =>
        BinRel.casesOn (motive := fun n _ => (Fin n → X.1) → Prop) r
          (fun y => X.2 (y 0) (y 1)) x }

theorem embed_of_eq (A B : BinStr) (h : A = B) :
    Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) := by
  subst h
  exact ⟨FirstOrder.Language.ElementaryEmbedding.refl binLang A.carrier⟩

theorem conclude {ι : Type 1} (G : ι → (Σ α : Type, α → α → Prop)) (i j : ι)
    (hij : i ≠ j)
    (φ : FirstOrder.Language.ElementaryEmbedding binLang
      (toBin (G i)).carrier (toBin (G j)).carrier) :
    ∃ i j : ι, i ≠ j ∧ ∃ f : (G i).1 → (G j).1, Function.Injective f ∧
      ∀ a b, (G i).2 a b ↔ (G j).2 (f a) (f b) := by
  refine ⟨i, j, hij, fun a => φ a, fun a b h => φ.injective h, fun a b => ?_⟩
  have h := φ.map_rel (n := 2) BinRel.rel ![a, b]
  exact h.symm

theorem main : Hypothesis → Result := by
  intro hyp ι hι G
  classical
  by_cases hS : Small.{0} ↥(Set.range fun o => toBin (G o))
  · let g : ι → ↥(Set.range fun o => toBin (G o)) :=
      fun o => ⟨toBin (G o), Set.mem_range_self o⟩
    by_cases hinj : Function.Injective g
    · exact (hι (small_of_injective hinj)).elim
    · have hex : ∃ i j, g i = g j ∧ i ≠ j := by
        by_contra hc
        apply hinj
        intro a b hab
        by_contra hne
        exact hc ⟨a, b, hab, hne⟩
      obtain ⟨i, j, hij, hne⟩ := hex
      have he : toBin (G i) = toBin (G j) := congrArg Subtype.val hij
      obtain ⟨φ⟩ := embed_of_eq _ _ he
      exact conclude G i j hne φ
  · obtain ⟨A, ⟨i, rfl⟩, B, ⟨j, rfl⟩, hne, ⟨φ⟩⟩ := hyp _ hS
    exact conclude G i j (fun h => hne (by subst h; rfl)) φ
