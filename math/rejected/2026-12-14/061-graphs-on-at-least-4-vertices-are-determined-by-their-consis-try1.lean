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
/-- If some bijection of vertices matches every 2-vertex-deleted subgraph of `G`
with the corresponding 2-vertex-deleted subgraph of `H` (and `G` has at least 4
vertices), then `G` and `H` are isomorphic. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    4 ≤ Fintype.card V →
    ∀ σ : V ≃ W,
      (∀ u v : V, u ≠ v →
        Nonempty (G.induce ({u, v}ᶜ : Set V) ≃g H.induce ({σ u, σ v}ᶜ : Set W))) →
      Nonempty (G ≃g H)

-- @@ Proof
/-- Restriction of a bijection to the complements of a point and its image. -/
def restrictEquiv {V W : Type} (σ : V ≃ W) (v : V) :
    ({v}ᶜ : Set V) ≃ ({σ v}ᶜ : Set W) where
  toFun x := ⟨σ x.1, fun h =>
    x.2 (Set.mem_singleton_iff.mpr (σ.injective (Set.mem_singleton_iff.mp h)))⟩
  invFun y := ⟨σ.symm y.1, fun h =>
    y.2 (Set.mem_singleton_iff.mpr (σ.symm_apply_eq.mp (Set.mem_singleton_iff.mp h)))⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.1)

/-- Deleting `x` from `G - a` is the same graph as deleting `{x, a}` from `G`. -/
def nestedIso {V : Type} (G : SimpleGraph V) (a : V) (x : ({a}ᶜ : Set V)) :
    (G.induce ({a}ᶜ : Set V)).induce ({x}ᶜ : Set ({a}ᶜ : Set V)) ≃g
      G.induce ({x.1, a}ᶜ : Set V) where
  toFun y := ⟨y.1.1, by
    intro hmem
    rcases (Set.mem_insert_iff.mp hmem) with h | h
    · exact y.2 (Set.mem_singleton_iff.mpr (Subtype.ext h))
    · exact y.1.2 h⟩
  invFun z := ⟨⟨z.1, fun h => z.2 (Set.mem_insert_of_mem _ h)⟩, fun h =>
    z.2 (Set.mem_insert_iff.mpr
      (Or.inl (congrArg Subtype.val (Set.mem_singleton_iff.mp h))))⟩
  left_inv y := rfl
  right_inv z := rfl
  map_rel_iff' := by
    first
    | exact Iff.rfl
    | (intro a b; exact Iff.rfl)
    | simp

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro V W _ _ G H hcard σ h2
  classical
  refine hyp V W G H (by omega) ⟨σ, fun v => ?_⟩
  have hc : 3 ≤ Fintype.card ({v}ᶜ : Set V) := by
    first
    | (rw [Fintype.card_compl_set, Fintype.card_unique]; omega)
    | (rw [Fintype.card_compl_set]; simp; omega)
    | (rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl,
          Set.toFinset_singleton, Finset.card_singleton]; omega)
    | (simp [← Set.toFinset_card, Finset.card_compl]; omega)
    | (simp; omega)
  refine hyp _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) hc
    ⟨restrictEquiv σ v, fun x => ?_⟩
  have hx : x.1 ≠ v := x.2
  obtain ⟨e⟩ := h2 x.1 v hx
  exact ⟨((nestedIso G v x).trans e).trans
    (nestedIso H (σ v) (restrictEquiv σ v x)).symm⟩
