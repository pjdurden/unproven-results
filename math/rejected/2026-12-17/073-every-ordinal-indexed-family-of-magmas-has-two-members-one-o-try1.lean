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
/-- Every ordinal-indexed family of magmas contains two members (at different
indices) such that the first embeds into the second by an injective
multiplicative map. -/
def Result : Prop :=
  ∀ (G : Ordinal.{0} → Type) [∀ i, Mul (G i)],
    ∃ i j : Ordinal.{0}, i ≠ j ∧ ∃ f : G i →ₙ* G j, Function.Injective f

-- @@ Proof
/-- Nodes of the graph encoding a magma: elements, pairs, and product markers. -/
inductive MNode (X : Type) : Type
  | el : X → MNode X
  | pr : X → X → MNode X
  | pd : X → X → MNode X

/-- The single binary relation encoding the multiplication. -/
def mrel {X : Type} [Mul X] : MNode X → MNode X → Prop
  | .el a, .el b => a = b
  | .el a, .pr x _ => a = x
  | .el _, .pd _ _ => False
  | .pr _ _, .pr _ _ => False
  | .pr _ y, .el b => b = y
  | .pr x y, .pd x' y' => x = x' ∧ y = y'
  | .pd x y, .el b => b = x * y
  | .pd _ _, .pr _ _ => False
  | .pd _ _, .pd _ _ => False

def magStr (X : Type) [Mul X] : binLang.Structure (MNode X) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun {n} _ xs => ∃ h : 1 < n, mrel (xs ⟨0, by omega⟩) (xs ⟨1, h⟩)

def encode (X : Type) [Mul X] : BinStr := ⟨MNode X, magStr X⟩

theorem node_cases {X : Type} (w : MNode X) :
    (∃ b, w = MNode.el b) ∨ (∃ x y, w = MNode.pr x y) ∨ (∃ x y, w = MNode.pd x y) := by
  cases w with
  | el b => exact Or.inl ⟨b, rfl⟩
  | pr x y => exact Or.inr (Or.inl ⟨x, y, rfl⟩)
  | pd x y => exact Or.inr (Or.inr ⟨x, y, rfl⟩)

theorem relMap_iff {X : Type} [Mul X] (xs : Fin 2 → (encode X).carrier) :
    @FirstOrder.Language.Structure.RelMap binLang (encode X).carrier _ 2 BinRel.rel xs ↔
      mrel (X := X) (xs 0) (xs 1) := by
  constructor
  · intro h
    obtain ⟨_, h⟩ := h
    exact h
  · intro h
    first
      | exact ⟨by decide, h⟩
      | exact Exists.intro (by decide) h

theorem emb_rel {X Y : Type} [Mul X] [Mul Y]
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (encode X).carrier (encode Y).carrier)
    (u v : (encode X).carrier) (h : mrel (X := X) u v) : mrel (X := Y) (φ u) (φ v) := by
  have h1 := (relMap_iff (X := X) ![u, v]).2 h
  have h2 := (φ.map_rel (BinRel.rel : binLang.Relations 2) ![u, v]).2 h1
  exact (relMap_iff (X := Y) (φ ∘ ![u, v])).1 h2

theorem phi_inj {M N : Type} [binLang.Structure M] [binLang.Structure N]
    (φ : FirstOrder.Language.ElementaryEmbedding binLang M N) : Function.Injective φ := by
  first
    | exact φ.injective
    | exact EmbeddingLike.injective φ
    | exact φ.toEmbedding.injective

theorem emb_of_eq {A B : BinStr} (h : A = B) :
    Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) := by
  subst h
  first
    | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl binLang A.carrier⟩
    | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl binLang _⟩
    | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl _ _⟩
    | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl⟩

theorem extract {X Y : Type} [Mul X] [Mul Y]
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (encode X).carrier (encode Y).carrier) :
    ∃ f : X →ₙ* Y, Function.Injective f := by
  have inj : Function.Injective φ := phi_inj φ
  have hel : ∀ a : X, ∃ b : Y, φ (MNode.el a) = MNode.el b := by
    intro a
    have h := emb_rel φ (MNode.el a) (MNode.el a) (by simp [mrel])
    rcases node_cases (φ (MNode.el a)) with ⟨b, hb⟩ | ⟨x', y', hb⟩ | ⟨x', y', hb⟩
    · exact ⟨b, hb⟩
    · rw [hb] at h; simp [mrel] at h
    · rw [hb] at h; simp [mrel] at h
  choose f0 hf0 using hel
  have hpr : ∀ x y : X, φ (MNode.pr x y) = MNode.pr (f0 x) (f0 y) := by
    intro x y
    have h1 := emb_rel φ (MNode.el x) (MNode.pr x y) (by simp [mrel])
    have h2 := emb_rel φ (MNode.pr x y) (MNode.el y) (by simp [mrel])
    rw [hf0] at h1 h2
    rcases node_cases (φ (MNode.pr x y)) with ⟨b, hb⟩ | ⟨x', y', hb⟩ | ⟨x', y', hb⟩
    · rw [hb] at h1
      simp [mrel] at h1
      subst h1
      have e : φ (MNode.pr x y) = φ (MNode.el x) := by rw [hb, hf0]
      have e2 := inj e
      first | cases e2 | exact MNode.noConfusion e2 | simp at e2
    · rw [hb] at h1 h2
      simp [mrel] at h1 h2
      subst h1
      subst h2
      exact hb
    · rw [hb] at h1
      simp [mrel] at h1
  have hpd : ∀ x y : X, φ (MNode.pd x y) = MNode.pd (f0 x) (f0 y) := by
    intro x y
    have h1 := emb_rel φ (MNode.pr x y) (MNode.pd x y) (by simp [mrel])
    rw [hpr] at h1
    rcases node_cases (φ (MNode.pd x y)) with ⟨b, hb⟩ | ⟨x', y', hb⟩ | ⟨x', y', hb⟩
    · rw [hb] at h1
      simp [mrel] at h1
      subst h1
      have e : φ (MNode.pd x y) = φ (MNode.el y) := by rw [hb, hf0]
      have e2 := inj e
      first | cases e2 | exact MNode.noConfusion e2 | simp at e2
    · rw [hb] at h1
      simp [mrel] at h1
    · rw [hb] at h1
      simp [mrel] at h1
      obtain ⟨h1a, h1b⟩ := h1
      subst h1a
      subst h1b
      exact hb
  have hmul : ∀ x y : X, f0 (x * y) = f0 x * f0 y := by
    intro x y
    have h := emb_rel φ (MNode.pd x y) (MNode.el (x * y)) (by simp [mrel])
    rw [hpd, hf0] at h
    simpa [mrel] using h
  refine ⟨{ toFun := f0, map_mul' := hmul }, ?_⟩
  intro a a' haa
  have haa' : f0 a = f0 a' := haa
  have e : φ (MNode.el a) = φ (MNode.el a') := by rw [hf0, hf0, haa']
  have e2 := inj e
  first | exact MNode.el.inj e2 | (cases e2; rfl) | simpa using e2

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro G inst
  have key : ∃ i j : Ordinal.{0}, i ≠ j ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang
        (encode (G i)).carrier (encode (G j)).carrier) := by
    by_cases hS : Small.{0} (Set.range (fun i : Ordinal.{0} => encode (G i)))
    · by_contra hcon
      apply not_small_ordinal.{0, 0}
      haveI := hS
      refine small_of_injective
        (f := fun i : Ordinal.{0} =>
          (⟨encode (G i), Set.mem_range_self i⟩ :
            Set.range (fun i : Ordinal.{0} => encode (G i)))) ?_
      intro a b hab
      by_contra hab'
      exact hcon ⟨a, b, hab', emb_of_eq (congrArg Subtype.val hab)⟩
    · obtain ⟨A, ⟨i, rfl⟩, B, ⟨j, rfl⟩, hAB, hφ⟩ := hyp _ hS
      refine ⟨i, j, ?_, hφ⟩
      rintro rfl
      exact hAB rfl
  obtain ⟨i, j, hij, ⟨φ⟩⟩ := key
  obtain ⟨f, hf⟩ := extract φ
  exact ⟨i, j, hij, f, hf⟩
