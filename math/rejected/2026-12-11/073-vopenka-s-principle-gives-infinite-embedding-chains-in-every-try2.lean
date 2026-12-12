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
/-- For every ordinal-indexed family of simple graphs and every ordinal `γ`, there is a
strictly increasing `ω`-sequence of indices above `γ` along which each graph embeds
(as an induced subgraph) into every later one. -/
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (γ : Ordinal.{0}),
    ∃ s : ℕ → Ordinal.{0}, StrictMono s ∧ γ ≤ s 0 ∧
      ∀ i j, i < j → Nonempty (SimpleGraph.Embedding (G (s i)) (G (s j)))

-- @@ Proof
/-- The edge relation of a binary structure. -/
def BinStr.R (A : BinStr) (x y : A.carrier) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := binLang) (M := A.carrier)
    (BinRel.rel : binLang.Relations 2) ![x, y]

theorem BinStr.R_map {A B : BinStr}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)
    (x y : A.carrier) : B.R (φ x) (φ y) ↔ A.R x y := by
  have h := φ.map_rel (BinRel.rel : binLang.Relations 2) ![x, y]
  have e : (φ ∘ ![x, y]) = ![φ x, φ y] := by
    funext i
    fin_cases i <;> first | rfl | simp
  first
  | (rw [e] at h; exact h)
  | (simp only [e] at h; exact h)
  | exact e ▸ h

/-- A binary structure from a relation. -/
def relStr {M : Type} (r : M → M → Prop) : FirstOrder.Language.Structure binLang M where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} s v =>
    BinRel.casesOn (motive := fun k _ => (Fin k → M) → Prop) s (fun w => r (w 0) (w 1)) v

/-- Ordinal tag ordered by `≤` (reflexive), graph part by adjacency (irreflexive). -/
def tagRel (α : Ordinal.{0}) {W : Type} (H : SimpleGraph W) :
    α.ToType ⊕ W → α.ToType ⊕ W → Prop
  | Sum.inl a, Sum.inl b => a ≤ b
  | Sum.inr x, Sum.inr y => H.Adj x y
  | _, _ => False

def famStr (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (α : Ordinal.{0}) :
    BinStr :=
  ⟨α.ToType ⊕ V α, relStr (tagRel α (G α))⟩

theorem famStr_R (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (α : Ordinal.{0})
    (x y : (famStr V G α).carrier) : (famStr V G α).R x y ↔ tagRel α (G α) x y := Iff.rfl

theorem ord_le_of_embedding {α β : Ordinal.{0}} (f : α.ToType ↪o β.ToType) : α ≤ β := by
  have h := Ordinal.type_le_iff'.2 ⟨f.ltEmbedding⟩
  first
  | exact (Ordinal.type_toType α).symm.le.trans (h.trans (Ordinal.type_toType β).le)
  | (rw [← Ordinal.type_toType α, ← Ordinal.type_toType β]; exact h)
  | simpa using h

theorem emb_of_eq {A B : BinStr} (h : A = B) :
    Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) := by
  subst h
  first
  | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl binLang _⟩
  | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl _ _⟩
  | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl⟩

theorem key {V : Ordinal.{0} → Type} {G : ∀ α, SimpleGraph (V α)} {α β : Ordinal.{0}}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang
      (famStr V G α).carrier (famStr V G β).carrier) :
    α ≤ β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β)) := by
  have hR : ∀ x y : (famStr V G α).carrier,
      tagRel β (G β) (φ x) (φ y) ↔ tagRel α (G α) x y := by
    intro x y
    exact BinStr.R_map φ x y
  have hl : ∀ a : α.ToType, ∃ c : β.ToType, φ (Sum.inl a) = Sum.inl c := by
    intro a
    have h := (hR (Sum.inl a) (Sum.inl a)).2 (le_refl a)
    revert h
    cases φ (Sum.inl a) with
    | inl c => intro _; exact ⟨c, rfl⟩
    | inr y => intro h; exact ((G β).irrefl (v := y) h).elim
  have hr : ∀ x : V α, ∃ y : V β, φ (Sum.inr x) = Sum.inr y := by
    intro x
    have h : ¬ tagRel β (G β) (φ (Sum.inr x)) (φ (Sum.inr x)) := fun h' =>
      (G α).irrefl (v := x) ((hR (Sum.inr x) (Sum.inr x)).1 h')
    revert h
    cases φ (Sum.inr x) with
    | inl c => intro h; exact (h (le_refl c)).elim
    | inr y => intro _; exact ⟨y, rfl⟩
  choose g hg using hl
  choose k hk using hr
  have hgle : ∀ a b, g a ≤ g b ↔ a ≤ b := by
    intro a b
    have h := hR (Sum.inl a) (Sum.inl b)
    rw [hg a, hg b] at h
    exact h
  have hkinj : Function.Injective k := by
    intro x y hxy
    have h : φ (Sum.inr x) = φ (Sum.inr y) := by rw [hk x, hk y, hxy]
    exact Sum.inr_injective (φ.injective h)
  refine ⟨ord_le_of_embedding (OrderEmbedding.ofMapLEIff g hgle),
    ⟨⟨⟨k, hkinj⟩, fun {a b} => ?_⟩⟩⟩
  have h := hR (Sum.inr a) (Sum.inr b)
  rw [hk a, hk b] at h
  exact h

theorem famStr_inj {V : Ordinal.{0} → Type} {G : ∀ α, SimpleGraph (V α)} :
    Function.Injective (famStr V G) := by
  intro α β h
  obtain ⟨φ⟩ := emb_of_eq h
  obtain ⟨ψ⟩ := emb_of_eq h.symm
  exact le_antisymm (key φ).1 (key ψ).1

theorem exists_pair (hyp : Hypothesis) (V : Ordinal.{0} → Type)
    (G : ∀ α, SimpleGraph (V α)) (C : Set Ordinal.{0}) (hC : ¬ BddAbove C) :
    ∃ α ∈ C, ∃ β ∈ C, α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β)) := by
  unfold Hypothesis at hyp
  have hS : ¬ Small.{0} (↥(famStr V G '' C)) := by
    intro hs
    apply hC
    have hinj : Function.Injective (fun a : C =>
        (⟨famStr V G a.1, Set.mem_image_of_mem (famStr V G) a.2⟩ : ↥(famStr V G '' C))) := by
      intro a b hab
      apply Subtype.ext
      apply famStr_inj
      exact congrArg Subtype.val hab
    have hsm : Small.{0} (↥C) := small_of_injective hinj
    first
    | exact @Ordinal.bddAbove_of_small C hsm
    | exact Ordinal.bddAbove_of_small (s := C)
  obtain ⟨A, hA, B, hB, hAB, ⟨φ⟩⟩ := hyp _ hS
  obtain ⟨α, hα, rfl⟩ := hA
  obtain ⟨β, hβ, rfl⟩ := hB
  have hk := key φ
  refine ⟨α, hα, β, hβ, lt_of_le_of_ne hk.1 ?_, hk.2⟩
  rintro rfl
  exact hAB rfl

abbrev badSet (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (γ : Ordinal.{0}) :
    Set Ordinal.{0} :=
  {α | γ ≤ α ∧ ¬ ∃ β, α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β))}

def chainSeq (nxt : Ordinal.{0} → Ordinal.{0}) (ε : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => ε
  | n + 1 => nxt (chainSeq nxt ε n)

theorem main : Hypothesis → Result := by
  intro hyp V G γ
  have hbdd : BddAbove (badSet V G γ) := by
    by_contra hC
    obtain ⟨α, hα, β, _, hlt, he⟩ := exists_pair hyp V G (badSet V G γ) hC
    have hα' : γ ≤ α ∧ ¬ ∃ β, α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β)) := hα
    exact hα'.2 ⟨β, hlt, he⟩
  obtain ⟨δ, hδ⟩ := hbdd
  have hδ1 : δ < δ + 1 := by
    first
    | exact lt_add_one δ
    | exact Order.lt_add_one_iff.2 le_rfl
    | exact Ordinal.lt_succ δ
  obtain ⟨ε, hγε, hδε⟩ : ∃ ε, γ ≤ ε ∧ δ < ε :=
    ⟨max γ (δ + 1), le_max_left _ _, lt_of_lt_of_le hδ1 (le_max_right _ _)⟩
  have hgood : ∀ α, ε ≤ α →
      ∃ β, α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β)) := by
    intro α hα
    by_contra hne
    have hmem : α ∈ badSet V G γ := by
      show γ ≤ α ∧ ¬ ∃ β, α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β))
      exact ⟨le_trans hγε hα, hne⟩
    have h1 : α ≤ δ := hδ hmem
    exact absurd (lt_of_lt_of_le hδε hα) (not_lt.2 h1)
  choose! nxt hnxt using hgood
  have hge : ∀ n, ε ≤ chainSeq nxt ε n := by
    intro n
    induction n with
    | zero => show ε ≤ ε; exact le_refl ε
    | succ n ih =>
      show ε ≤ nxt (chainSeq nxt ε n)
      exact le_trans ih (hnxt _ ih).1.le
  have hstep : ∀ n, chainSeq nxt ε n < chainSeq nxt ε (n + 1) ∧
      Nonempty (SimpleGraph.Embedding (G (chainSeq nxt ε n)) (G (chainSeq nxt ε (n + 1)))) :=
    fun n => hnxt _ (hge n)
  have hchain : ∀ k i, Nonempty (SimpleGraph.Embedding (G (chainSeq nxt ε i))
      (G (chainSeq nxt ε (i + k + 1)))) := by
    intro k
    induction k with
    | zero => intro i; exact (hstep i).2
    | succ k ih =>
      intro i
      obtain ⟨e⟩ := ih i
      obtain ⟨e'⟩ := (hstep (i + k + 1)).2
      have hk : i + (k + 1) + 1 = i + k + 1 + 1 := by omega
      rw [hk]
      exact ⟨e.trans e'⟩
  refine ⟨chainSeq nxt ε, strictMono_nat_of_lt_succ (fun n => (hstep n).1), hγε, ?_⟩
  intro i j hij
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  exact hchain k i
