-- @@ Hyp
/-- Two graphs are *hypomorphic* when some bijection `σ` between their vertex sets
makes the vertex-deleted subgraph `G - v` isomorphic to `H - σ v` for every vertex `v`.
That is the same as saying their decks (the multisets of isomorphism classes of
one-vertex-deleted subgraphs) are equal. -/
def Hypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V,
    Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set W))

/-- Reconstruction conjecture (Kelly–Ulam): a finite simple graph with at least 3 vertices
is determined up to isomorphism by its deck. -/
def Hypothesis : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Fintype.card V →
    Hypomorphic G H →
    Nonempty (G ≃g H)

-- @@ Stmt
/-- A finite graph on at least 3 vertices whose deck is closed under complementation
(each card `G - v` is the complement of the card `G - σ v`) is self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({σ v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)

-- @@ Proof
/-- Inducing on a vertex set commutes with taking complements. -/
def complInduceIso {V : Type} (G : SimpleGraph V) (s : Set V) :
    (Gᶜ).induce s ≃g (G.induce s)ᶜ :=
  { toEquiv := Equiv.refl _,
    map_rel_iff' := by
      intro a b
      change (a ≠ b ∧ ¬ G.Adj a.1 b.1) ↔ (a.1 ≠ b.1 ∧ ¬ G.Adj a.1 b.1)
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun e => h1 (Subtype.ext e), h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun e => h1 (congrArg Subtype.val e), h2⟩⟩ }

theorem main : Hypothesis → Result := by
  intro h V _ G hV hσ
  obtain ⟨σ, hσ⟩ := hσ
  refine h V V G Gᶜ hV ?_
  unfold Hypomorphic
  exact ⟨σ, fun v => by
    obtain ⟨e⟩ := hσ v
    exact ⟨e.trans (complInduceIso G _).symm⟩⟩
