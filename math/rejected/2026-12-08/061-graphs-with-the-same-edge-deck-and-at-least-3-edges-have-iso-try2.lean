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
/-- The line graph: vertices are edges of `G`, adjacent when distinct and sharing an endpoint. -/
def lineG {V : Type} (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj x y := (x : Sym2 V) ≠ (y : Sym2 V) ∧ ∃ v, v ∈ (x : Sym2 V) ∧ v ∈ (y : Sym2 V)
  symm := by
    constructor
    intro x y h
    obtain ⟨h1, v, hv1, hv2⟩ := h
    exact ⟨fun h' => h1 h'.symm, v, hv2, hv1⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

/-- `G` and `H` have the same edge-deck: some bijection of edge sets matches every
edge-deleted subgraph up to isomorphism. -/
def EdgeHypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ τ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
    Nonempty (G.deleteEdges ({(e : Sym2 V)} : Set (Sym2 V)) ≃g
      H.deleteEdges ({(τ e : Sym2 W)} : Set (Sym2 W)))

/-- Edge-hypomorphic finite graphs with at least 3 edges have isomorphic line graphs. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Nat.card G.edgeSet → EdgeHypomorphic G H → Nonempty (lineG G ≃g lineG H)

-- @@ Proof
theorem adj_map_iff {V W : Type} (f : V → W) (hf : Function.Injective f) (a b : Sym2 V) :
    (Sym2.map f a ≠ Sym2.map f b ∧ ∃ w, w ∈ Sym2.map f a ∧ w ∈ Sym2.map f b) ↔
    (a ≠ b ∧ ∃ v, v ∈ a ∧ v ∈ b) := by
  constructor
  · rintro ⟨h1, w, h2, h3⟩
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp h2
    obtain ⟨v', hv', hvv⟩ := Sym2.mem_map.mp h3
    have hvv' : v' = v := hf hvv
    rw [hvv'] at hv'
    exact ⟨fun h => h1 (congrArg (Sym2.map f) h), v, hv, hv'⟩
  · rintro ⟨h1, v, h2, h3⟩
    exact ⟨fun h => h1 (Sym2.map.injective hf h), f v, Sym2.mem_map.mpr ⟨v, h2, rfl⟩,
      Sym2.mem_map.mpr ⟨v, h3, rfl⟩⟩

theorem map_mem {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (z : Sym2 V) (hz : z ∈ G.edgeSet) : Sym2.map φ z ∈ H.edgeSet := by
  induction z using Sym2.ind
  rename_i x y
  show s(φ x, φ y) ∈ H.edgeSet
  simp only [SimpleGraph.mem_edgeSet] at hz ⊢
  exact (RelIso.map_rel_iff φ).mpr hz

theorem map_inv {V W : Type} (f : V → W) (g : W → V) (h : ∀ x, g (f x) = x) (z : Sym2 V) :
    Sym2.map g (Sym2.map f z) = z := by
  induction z using Sym2.ind
  rename_i x y
  show s(g (f x), g (f y)) = s(x, y)
  rw [h, h]

/-- An isomorphism of graphs induces an isomorphism of line graphs. -/
def lineIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    lineG G ≃g lineG H where
  toFun e := ⟨Sym2.map φ e.1, map_mem φ e.1 e.2⟩
  invFun e := ⟨Sym2.map (RelIso.symm φ) e.1, map_mem (RelIso.symm φ) e.1 e.2⟩
  left_inv e := Subtype.ext
    (map_inv φ (RelIso.symm φ) (fun x => RelIso.symm_apply_apply φ x) e.1)
  right_inv e := Subtype.ext
    (map_inv (RelIso.symm φ) φ (fun x => RelIso.apply_symm_apply φ x) e.1)
  map_rel_iff' := by
    intro a b
    exact adj_map_iff φ (RelIso.injective φ) a.1 b.1

theorem mem_del {V : Type} (G : SimpleGraph V) (e : G.edgeSet)
    (y : (G.deleteEdges ({(e : Sym2 V)} : Set (Sym2 V))).edgeSet) :
    (y : Sym2 V) ∈ G.edgeSet \ ({(e : Sym2 V)} : Set (Sym2 V)) := by
  rw [← SimpleGraph.edgeSet_deleteEdges]
  exact y.2

/-- Deleting the vertex `e` of the line graph is the line graph of `G` minus the edge `e`. -/
def lineDel {V : Type} (G : SimpleGraph V) (e : G.edgeSet) :
    (lineG G).induce ({e}ᶜ : Set G.edgeSet) ≃g
      lineG (G.deleteEdges ({(e : Sym2 V)} : Set (Sym2 V))) where
  toFun x := ⟨x.1.1, by
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨x.1.2, fun h => ?_⟩
    have hx : x.1 ∉ ({e} : Set G.edgeSet) := x.2
    exact hx (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp h)))⟩
  invFun y := ⟨⟨y.1, (mem_del G e y).1⟩, by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      exact (mem_del G e y).2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))⟩
  left_inv x := rfl
  right_inv y := rfl
  map_rel_iff' := Iff.rfl

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  rintro hyp V W _ _ G H h3 ⟨τ, hτ⟩
  classical
  have h3' : 3 ≤ Fintype.card G.edgeSet := by
    rw [← Nat.card_eq_fintype_card]
    exact h3
  apply hyp (↥G.edgeSet) (↥H.edgeSet) (lineG G) (lineG H) h3'
  unfold Hypomorphic
  refine ⟨τ, fun e => ?_⟩
  obtain ⟨φ⟩ := hτ e
  exact ⟨(lineDel G e).trans ((lineIso φ).trans (lineDel H (τ e)).symm)⟩
