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
/-- If each one-vertex-deleted subgraph of `G` is the complement of the corresponding
one-vertex-deleted subgraph of `H` (under some bijection of vertices), and `G` has at
least 3 vertices, then `G` is isomorphic to the complement of `H`. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Fintype.card V →
    (∃ σ : V ≃ W, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g (H.induce ({σ v}ᶜ : Set W))ᶜ)) →
    Nonempty (G ≃g Hᶜ)

-- @@ Proof
/-- Complement commutes with taking an induced subgraph. -/
def complInduce {W : Type} (H : SimpleGraph W) (s : Set W) :
    (H.induce s)ᶜ ≃g (Hᶜ).induce s where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro a b
    change (a.1 ≠ b.1 ∧ ¬ H.Adj a.1 b.1) ↔ (a ≠ b ∧ ¬ H.Adj a.1 b.1)
    simp only [ne_eq, Subtype.val_inj]

theorem main : Hypothesis → Result := by
  intro hyp V W _ _ G H hc hG
  obtain ⟨σ, hσ⟩ := hG
  exact hyp V W G Hᶜ hc
    ⟨σ, fun v => (hσ v).map fun e => RelIso.trans e (complInduce H ({σ v}ᶜ : Set W))⟩

theorem reverse : Result → Hypothesis := by
  intro hR V W _ _ G H hc hG
  obtain ⟨σ, hσ⟩ := hG
  have key : ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g ((Hᶜ).induce ({σ v}ᶜ : Set W))ᶜ) := by
    intro v
    obtain ⟨e⟩ := hσ v
    have f := complInduce Hᶜ ({σ v}ᶜ : Set W)
    rw [compl_compl] at f
    exact ⟨RelIso.trans e (RelIso.symm f)⟩
  have h := hR V W G Hᶜ hc ⟨σ, key⟩
  rw [compl_compl] at h
  exact h
