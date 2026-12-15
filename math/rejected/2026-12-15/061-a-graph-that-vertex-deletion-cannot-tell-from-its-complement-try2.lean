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
/-- `Alike k V W G H` compares two graphs by `k` rounds of vertex deletion.
With no rounds left, we only compare whether each graph has an edge.
With `k + 1` rounds left, some bijection `σ` must make `G - v` and `H - σ v`
alike for `k` rounds, for every vertex `v`. The bijections used in later rounds
may depend on all earlier deletions and need not be related to each other.
For graphs on `k + 2` vertices the comparison ends at graphs on two vertices. -/
def Alike : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => (∃ a b, G.Adj a b) ↔ (∃ a b, H.Adj a b)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      Alike k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- If a graph on `k + 2` vertices cannot be told from its complement by deleting
vertices down to two, then it has an automorphism all of whose odd powers fix
at most one vertex. -/
def Result : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = k + 2 →
    Alike k V V G Gᶜ →
    ∃ α : G ≃g G, ∀ m : ℕ, Odd m →
      ∀ u v : V, (⇑α)^[m] u = u → (⇑α)^[m] v = v → u = v

-- @@ Proof
theorem alike_zero {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    Alike 0 V W G H ↔ ((∃ a b, G.Adj a b) ↔ (∃ a b, H.Adj a b)) := by
  first
  | exact Iff.rfl
  | simp only [Alike]
  | rw [Alike]

theorem alike_succ {V W : Type} (k : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) :
    Alike (k + 1) V W G H ↔ ∃ σ : V ≃ W, ∀ v : V,
      Alike k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) := by
  first
  | exact Iff.rfl
  | simp only [Alike]
  | rw [Alike]

/-- Deleting one vertex lowers the number of vertices by one. -/
theorem card_del {V : Type} [Finite V] (v : V) {n : ℕ} (h : Nat.card V = n + 1) :
    Nat.card ↥({v}ᶜ : Set V) = n := by
  classical
  first
  | (have h1 := Set.ncard_add_ncard_compl ({v} : Set V)
     rw [Set.ncard_singleton, h] at h1
     have h2 : Nat.card ↥({v}ᶜ : Set V) = ({v}ᶜ : Set V).ncard :=
       Nat.card_coe_set_eq _
     omega)
  | (have e : Option {b : V // b ≠ v} ≃ V := Equiv.optionSubtypeNe v
     have h1 := Nat.card_congr e
     rw [Finite.card_option, h] at h1
     have h2 : Nat.card ↥({v}ᶜ : Set V) = Nat.card {b : V // b ≠ v} := rfl
     omega)
  | (haveI : Fintype V := Fintype.ofFinite V
     rw [Nat.card_eq_fintype_card] at h ⊢
     rw [Fintype.card_compl_set, h]
     simp)

/-- On two vertices, any two different vertices cover everything. -/
theorem cover_two {V : Type} [Finite V] (h : Nat.card V = 2) (u v w : V)
    (huv : u ≠ v) : w = u ∨ w = v := by
  obtain ⟨f⟩ : Nonempty (V ≃ Fin 2) := by
    haveI : Fintype V := Fintype.ofFinite V
    have h' : Fintype.card V = 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact h
    exact Fintype.card_eq.mp (h'.trans (Fintype.card_fin 2).symm)
  have cov : ∀ i j l : Fin 2, i ≠ j → l = i ∨ l = j := by decide
  have h1 : f u ≠ f v := fun e => huv (f.injective e)
  exact (cov (f u) (f v) (f w) h1).imp
    (fun e => f.injective e) (fun e => f.injective e)

/-- On two vertices, one edge means that every two different vertices are joined. -/
theorem adj_of_two {V : Type} [Finite V] (h : Nat.card V = 2) (G : SimpleGraph V)
    {a b x y : V} (hab : G.Adj a b) (hxy : x ≠ y) : G.Adj x y := by
  have hne : a ≠ b := G.ne_of_adj hab
  rcases cover_two h a b x hne with hx | hx
  · rcases cover_two h a b y hne with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, hy]
      exact hab
  · rcases cover_two h a b y hne with hy | hy
    · rw [hx, hy]
      exact hab.symm
    · exact absurd (hx.trans hy.symm) hxy

/-- Under the hypothesis, graphs that deletion cannot tell apart are isomorphic. -/
theorem alike_iso (hyp : Hypothesis) : ∀ (k : ℕ) (V W : Type) [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    Nat.card V = k + 2 → Nat.card W = k + 2 →
    Alike k V W G H → Nonempty (G ≃g H) := by
  intro k
  induction k with
  | zero =>
    intro V W _ _ G H hV hW h
    have hV2 : Nat.card V = 2 := by omega
    have hW2 : Nat.card W = 2 := by omega
    have h0 := (alike_zero G H).mp h
    obtain ⟨e⟩ : Nonempty (V ≃ W) := by
      haveI : Fintype V := Fintype.ofFinite V
      haveI : Fintype W := Fintype.ofFinite W
      have h1 : Fintype.card V = 2 := by
        rw [← Nat.card_eq_fintype_card]
        exact hV2
      have h2 : Fintype.card W = 2 := by
        rw [← Nat.card_eq_fintype_card]
        exact hW2
      exact Fintype.card_eq.mp (h1.trans h2.symm)
    have key : ∀ a b : V, H.Adj (e a) (e b) ↔ G.Adj a b := by
      intro a b
      constructor
      · intro hab
        obtain ⟨x, y, hxy⟩ := h0.mpr ⟨_, _, hab⟩
        exact adj_of_two hV2 G hxy
          (fun hE => H.ne_of_adj hab (congrArg (fun z => e z) hE))
      · intro hab
        obtain ⟨x, y, hxy⟩ := h0.mp ⟨_, _, hab⟩
        exact adj_of_two hW2 H hxy
          (fun hE => G.ne_of_adj hab (e.injective hE))
    exact ⟨⟨e, fun {a b} => key a b⟩⟩
  | succ k ih =>
    intro V W _ _ G H hV hW h
    obtain ⟨σ, hσ⟩ := (alike_succ k G H).mp h
    haveI : Fintype V := Fintype.ofFinite V
    haveI : Fintype W := Fintype.ofFinite W
    have h3 : 3 ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, hV]
      omega
    have hypo : Hypomorphic G H := by
      refine ⟨σ, fun v => ?_⟩
      have c1 : Nat.card ↥({v}ᶜ : Set V) = k + 2 :=
        card_del v (n := k + 2) (by omega)
      have c2 : Nat.card ↥({σ v}ᶜ : Set W) = k + 2 :=
        card_del (σ v) (n := k + 2) (by omega)
      exact ih ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) c1 c2 (hσ v)
    exact hyp V W G H h3 hypo

/-- `f` is injective and exchanges edges and non-edges of `G`. -/
def Anti {V : Type} (G : SimpleGraph V) (f : V → V) : Prop :=
  ∀ a b : V, a ≠ b → f a ≠ f b ∧ (G.Adj (f a) (f b) ↔ ¬ G.Adj a b)

/-- Odd iterates of an exchanging map are exchanging. -/
theorem anti_iter {V : Type} {G : SimpleGraph V} {f : V → V} (hf : Anti G f) (j : ℕ) :
    Anti G (f^[2 * j + 1]) := by
  induction j with
  | zero =>
    intro a b hab
    exact hf a b hab
  | succ j ih =>
    intro a b hab
    have h1 := hf a b hab
    have h2 := hf _ _ h1.1
    have h3 := ih _ _ h2.1
    have e : ∀ x, f^[2 * (j + 1) + 1] x = f^[2 * j + 1] (f (f x)) := by
      intro x
      have hn : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
      rw [hn, Function.iterate_succ_apply f (2 * j + 1 + 1) x,
        Function.iterate_succ_apply f (2 * j + 1) (f x)]
    rw [e a, e b]
    exact ⟨h3.1, h3.2.trans ((not_congr h2.2).trans
      ((not_congr (not_congr h1.2)).trans not_not))⟩

/-- Iterating `f ∘ f` is the same as applying the iterate of `f` twice. -/
theorem iter_sq {V : Type} (f : V → V) (m : ℕ) (x : V) :
    (f ∘ f)^[m] x = f^[m] (f^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have h1 : (f ∘ f)^[m + 1] x = (f ∘ f)^[m] (f (f x)) := rfl
    have h2 : f^[m + 1] (f^[m + 1] x) = f^[m] (f (f^[m] (f x))) := rfl
    have h3 : f (f^[m] (f x)) = f^[m] (f (f x)) :=
      (Function.iterate_succ_apply' f m (f x)).symm
    rw [h1, ih, h2, h3]

/-- A vertex fixed by the square of an exchanging map is fixed by the map. -/
theorem fixed_of_sq {V : Type} {G : SimpleGraph V} {g : V → V} (hg : Anti G g)
    {u : V} (e : g (g u) = u) : g u = u := by
  by_contra hne
  have h2 := (hg u (g u) (Ne.symm hne)).2
  rw [e] at h2
  exact iff_not_self ((G.adj_comm u (g u)).trans h2)

/-- The square of an exchanging map has at most one fixed vertex. -/
theorem fixed_unique {V : Type} {G : SimpleGraph V} {g : V → V} (hg : Anti G g)
    {u v : V} (hu : g (g u) = u) (hv : g (g v) = v) : u = v := by
  have hu' := fixed_of_sq hg hu
  have hv' := fixed_of_sq hg hv
  by_contra huv
  have h := (hg u v huv).2
  rw [hu', hv'] at h
  exact iff_not_self h

/-- The square of an exchanging permutation is the required automorphism. -/
theorem exists_symm {V : Type} (G : SimpleGraph V) (f : V ≃ V)
    (hf : Anti G (fun x => f x)) :
    ∃ α : G ≃g G, ∀ m : ℕ, Odd m →
      ∀ u v : V, (⇑α)^[m] u = u → (⇑α)^[m] v = v → u = v := by
  have hs : ∀ a b : V, G.Adj (f (f a)) (f (f b)) ↔ G.Adj a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      exact iff_of_false (fun h => G.ne_of_adj h rfl) (fun h => G.ne_of_adj h rfl)
    · have h1 := hf a b hab
      have h2 := hf _ _ h1.1
      exact h2.2.trans ((not_congr h1.2).trans not_not)
  refine ⟨⟨f.trans f, fun {a b} => hs a b⟩, ?_⟩
  rintro m ⟨j, rfl⟩ u v hu hv
  have hu' := (iter_sq (fun x => f x) (2 * j + 1) u).symm.trans hu
  have hv' := (iter_sq (fun x => f x) (2 * j + 1) v).symm.trans hv
  exact fixed_unique (anti_iter hf j) hu' hv'

/-- An isomorphism onto the complement exchanges edges and non-edges. -/
theorem anti_of_iso {V : Type} (G : SimpleGraph V) (φ : G ≃g Gᶜ) :
    Anti G (fun x => φ.toEquiv x) := by
  intro a b hab
  have hne : φ.toEquiv a ≠ φ.toEquiv b := fun e => hab (φ.toEquiv.injective e)
  have h : Gᶜ.Adj (φ.toEquiv a) (φ.toEquiv b) ↔ G.Adj a b := φ.map_rel_iff'
  rw [SimpleGraph.compl_adj] at h
  refine ⟨hne, ?_, ?_⟩
  · intro hA hG
    exact (h.mpr hG).2 hA
  · intro hn
    by_contra hA
    exact hn (h.mp ⟨hne, hA⟩)

theorem main : Hypothesis → Result := by
  intro hyp k V _ G hV h
  have hN : Nat.card V = k + 2 := by
    rw [Nat.card_eq_fintype_card]
    exact hV
  obtain ⟨φ⟩ := alike_iso hyp k V V G Gᶜ hN hN h
  exact exists_symm G φ.toEquiv (anti_of_iso G φ)
