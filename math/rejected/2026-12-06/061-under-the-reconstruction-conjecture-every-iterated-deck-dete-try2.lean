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
/-- Iterated hypomorphism: level `0` is isomorphism, and level `k+1` asks for a vertex
bijection `σ` such that each card `G - v` is level-`k` hypomorphic to `H - σ v`. -/
def IterHypomorphic : (k : ℕ) → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHypomorphic k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- For every `k`, finite graphs on at least `k + 2` vertices are determined up to
isomorphism by their `k`-th iterated deck. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHypomorphic k V W G H → Nonempty (G ≃g H)

-- @@ Proof
theorem card_compl_singleton_add_one {V : Type} [Fintype V] (v : V)
    [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card ↥({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  have e : Option ↥({v}ᶜ : Set V) ≃ V :=
    (Equiv.optionCongr
      (Equiv.subtypeEquivRight (p := fun x => x ∈ ({v}ᶜ : Set V)) (q := fun x => x ≠ v)
        (fun x => by first | exact Iff.rfl | simp))).trans (Equiv.optionSubtypeNe v)
  have h := Fintype.card_congr e
  rw [Fintype.card_option] at h
  exact h

theorem iter_main (hyp : Hypothesis) :
    ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
      k + 2 ≤ Fintype.card V → IterHypomorphic k V W G H → Nonempty (G ≃g H) := by
  unfold Hypothesis at hyp
  intro k
  induction k with
  | zero =>
    intro V W _ _ G H _ h
    exact h
  | succ k ih =>
    intro V W _ _ G H hcard h
    classical
    obtain ⟨σ, hσ⟩ := h
    refine hyp V W G H (by omega) ?_
    unfold Hypomorphic
    refine ⟨σ, fun v => ?_⟩
    have hc := card_compl_singleton_add_one v
    exact ih _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) (by omega) (hσ v)

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  exact iter_main hyp

theorem reverse : Result → Hypothesis := by
  intro r
  unfold Hypothesis
  intro V W _ _ G H hcard h
  refine r 1 V W G H (by omega) ?_
  exact h
