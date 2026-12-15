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
/-- A graph isomorphism from `G` to `H` that preserves the vertex colours. -/
def ColorIso {V W C : Type} (G : SimpleGraph V) (c : V → C)
    (H : SimpleGraph W) (d : W → C) : Prop :=
  ∃ φ : G ≃g H, ∀ v : V, d (φ v) = c v

/-- Two coloured graphs have the same coloured deck: some bijection `σ` matches
the coloured card `G - v` with the coloured card `H - σ v`. The colour of the deleted
vertex is not recorded, and `σ` is not assumed to respect colours. -/
def ColorHypomorphic {V W C : Type} (G : SimpleGraph V) (c : V → C)
    (H : SimpleGraph W) (d : W → C) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V,
    ColorIso (G.induce ({v}ᶜ : Set V)) (fun u => c u.1)
      (H.induce ({σ v}ᶜ : Set W)) (fun u => d u.1)

/-- Every finite vertex-coloured graph on at least 3 vertices, with colours from any type,
is determined up to colour-preserving isomorphism by its coloured deck. -/
def Result : Prop :=
  ∀ (C V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (c : V → C) (H : SimpleGraph W) (d : W → C),
    3 ≤ Fintype.card V →
    ColorHypomorphic G c H d →
    ColorIso G c H d

-- @@ Proof
/-- Oriented adjacency for the gadget graph. -/
def extRel {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ) :
    V ⊕ {x // x ∈ F} → V ⊕ {x // x ∈ F} → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr x => r u x.1
  | Sum.inr _, _ => False

/-- `G` with one new vertex for each `x ∈ F`, joined to those `v` with `r v x`. -/
def GExt {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ) :
    SimpleGraph (V ⊕ {x // x ∈ F}) :=
  SimpleGraph.fromRel (extRel G r F)

theorem ext_ll {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ) (u v : V) :
    (GExt G r F).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  unfold GExt
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact (show G.Adj v u from h).symm
  · intro h
    exact ⟨fun e => h.ne (Sum.inl.inj e), Or.inl h⟩

theorem ext_lr {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ) (u : V)
    (x : {x // x ∈ F}) :
    (GExt G r F).Adj (Sum.inl u) (Sum.inr x) ↔ r u x.1 := by
  unfold GExt
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact False.elim h
  · intro h
    exact ⟨by simp, Or.inl h⟩

theorem ext_rl {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ)
    (x : {x // x ∈ F}) (u : V) :
    (GExt G r F).Adj (Sum.inr x) (Sum.inl u) ↔ r u x.1 :=
  (SimpleGraph.adj_comm _ _ _).trans (ext_lr G r F u x)

theorem ext_rr {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ)
    (x y : {x // x ∈ F}) :
    (GExt G r F).Adj (Sum.inr x) (Sum.inr y) ↔ False := by
  unfold GExt
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h
  · intro h
    exact h.elim

/-- A map that hits everything except `b` gives an isomorphism onto the card at `b`. -/
theorem iso_of_map {A B : Type} (K : SimpleGraph A) (L : SimpleGraph B) (b : B) (f : A → B)
    (hf : Function.Injective f) (hb : ∀ a, f a ≠ b) (hs : ∀ y, y ≠ b → ∃ a, f a = y)
    (ha : ∀ a a', L.Adj (f a) (f a') ↔ K.Adj a a') :
    Nonempty (K ≃g L.induce ({b}ᶜ : Set B)) := by
  let g : A → ↥({b}ᶜ : Set B) := fun a => ⟨f a, Set.mem_compl_singleton_iff.mpr (hb a)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a a' h
      have h2 := congrArg Subtype.val h
      exact hf h2
    · rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := hs y (Set.mem_compl_singleton_iff.mp hy)
      exact ⟨a, rfl⟩
  exact ⟨{ toEquiv := Equiv.ofBijective g hg
           map_rel_iff' := by
            intro a a'
            exact ha a a' }⟩

def insF {V : Type} (F : Finset ℕ) (x : {x // x ∈ F}) :
    V ⊕ {y // y ∈ F.erase x.1} → V ⊕ {y // y ∈ F}
  | Sum.inl u => Sum.inl u
  | Sum.inr y => Sum.inr ⟨y.1, Finset.mem_of_mem_erase y.2⟩

/-- Deleting a new vertex gives a smaller gadget graph. -/
theorem ext_del_inr {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ)
    (x : {x // x ∈ F}) :
    Nonempty (GExt G r (F.erase x.1) ≃g
      (GExt G r F).induce ({Sum.inr x}ᶜ : Set (V ⊕ {y // y ∈ F}))) := by
  refine iso_of_map (GExt G r (F.erase x.1)) (GExt G r F) (Sum.inr x) (insF F x) ?_ ?_ ?_ ?_
  · rintro (u | y) (u' | y') h
    · have h2 : u = u' := Sum.inl.inj h
      exact congrArg Sum.inl h2
    · simp [insF] at h
    · simp [insF] at h
    · have h2 : (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : {z // z ∈ F})
          = ⟨y'.1, Finset.mem_of_mem_erase y'.2⟩ := Sum.inr.inj h
      have h3 := congrArg Subtype.val h2
      exact congrArg Sum.inr (Subtype.ext h3)
  · rintro (u | y) h
    · simp [insF] at h
    · have h2 : (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : {z // z ∈ F}) = x := Sum.inr.inj h
      have h3 := congrArg Subtype.val h2
      exact Finset.ne_of_mem_erase y.2 h3
  · rintro (u | y) hy
    · exact ⟨Sum.inl u, rfl⟩
    · have hne : y.1 ≠ x.1 := fun e => hy (congrArg Sum.inr (Subtype.ext e))
      exact ⟨Sum.inr ⟨y.1, Finset.mem_erase.mpr ⟨hne, y.2⟩⟩, rfl⟩
  · rintro (u | y) (u' | y')
    · exact (ext_ll G r F u u').trans (ext_ll G r (F.erase x.1) u u').symm
    · exact (ext_lr G r F u ⟨y'.1, Finset.mem_of_mem_erase y'.2⟩).trans
        (ext_lr G r (F.erase x.1) u y').symm
    · exact (ext_rl G r F ⟨y.1, Finset.mem_of_mem_erase y.2⟩ u').trans
        (ext_rl G r (F.erase x.1) y u').symm
    · exact (ext_rr G r F ⟨y.1, Finset.mem_of_mem_erase y.2⟩
        ⟨y'.1, Finset.mem_of_mem_erase y'.2⟩).trans
        (ext_rr G r (F.erase x.1) y y').symm

def insV {V : Type} (v : V) (F : Finset ℕ) :
    ↥({v}ᶜ : Set V) ⊕ {y // y ∈ F} → V ⊕ {y // y ∈ F}
  | Sum.inl u => Sum.inl u.1
  | Sum.inr y => Sum.inr y

/-- Deleting an old vertex gives the gadget graph over the card. -/
theorem ext_del_inl {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ) (v : V) :
    Nonempty (GExt (G.induce ({v}ᶜ : Set V)) (fun u : ↥({v}ᶜ : Set V) => r u.1) F ≃g
      (GExt G r F).induce ({Sum.inl v}ᶜ : Set (V ⊕ {y // y ∈ F}))) := by
  refine iso_of_map (GExt (G.induce ({v}ᶜ : Set V)) (fun u : ↥({v}ᶜ : Set V) => r u.1) F)
    (GExt G r F) (Sum.inl v) (insV v F) ?_ ?_ ?_ ?_
  · rintro (u | y) (u' | y') h
    · have h2 : u.1 = u'.1 := Sum.inl.inj h
      exact congrArg Sum.inl (Subtype.ext h2)
    · simp [insV] at h
    · simp [insV] at h
    · have h2 : y = y' := Sum.inr.inj h
      exact congrArg Sum.inr h2
  · rintro (u | y) h
    · have h2 : u.1 = v := Sum.inl.inj h
      exact Set.mem_compl_singleton_iff.mp u.2 h2
    · simp [insV] at h
  · rintro (u | y) hy
    · exact ⟨Sum.inl ⟨u, Set.mem_compl_singleton_iff.mpr
        (fun e => hy (congrArg Sum.inl e))⟩, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  · rintro (u | y) (u' | y')
    · exact (ext_ll G r F u.1 u'.1).trans
        (ext_ll (G.induce ({v}ᶜ : Set V)) (fun u : ↥({v}ᶜ : Set V) => r u.1) F u u').symm
    · exact (ext_lr G r F u.1 y').trans
        (ext_lr (G.induce ({v}ᶜ : Set V)) (fun u : ↥({v}ᶜ : Set V) => r u.1) F u y').symm
    · exact (ext_rl G r F y u'.1).trans
        (ext_rl (G.induce ({v}ᶜ : Set V)) (fun u : ↥({v}ᶜ : Set V) => r u.1) F y u').symm
    · exact (ext_rr G r F y y').trans
        (ext_rr (G.induce ({v}ᶜ : Set V)) (fun u : ↥({v}ᶜ : Set V) => r u.1) F y y').symm

/-- A compatible isomorphism extends to gadget graphs. -/
theorem ext_congr {V W : Type} (G : SimpleGraph V) (r : V → ℕ → Prop)
    (H : SimpleGraph W) (s : W → ℕ → Prop) (F : Finset ℕ) (φ : G ≃g H)
    (h : ∀ v x, s (φ v) x ↔ r v x) :
    Nonempty (GExt G r F ≃g GExt H s F) := by
  let e : V ⊕ {x // x ∈ F} ≃ W ⊕ {x // x ∈ F} := Equiv.sumCongr φ.toEquiv (Equiv.refl _)
  have key : ∀ a b, (GExt H s F).Adj (e a) (e b) ↔ (GExt G r F).Adj a b := by
    rintro (u | x) (u' | x')
    · have t : H.Adj (φ u) (φ u') ↔ G.Adj u u' := φ.map_adj_iff
      exact (ext_ll H s F (φ u) (φ u')).trans (t.trans (ext_ll G r F u u').symm)
    · exact (ext_lr H s F (φ u) x').trans ((h u x'.1).trans (ext_lr G r F u x').symm)
    · exact (ext_rl H s F x (φ u')).trans ((h u' x.1).trans (ext_rl G r F x u').symm)
    · exact (ext_rr H s F x x').trans (ext_rr G r F x x').symm
  exact ⟨{ toEquiv := e
           map_rel_iff' := by
            intro a b
            exact key a b }⟩

/-- One bootstrapping step: smaller gadgets supply the missing cards. -/
theorem ext_step (hyp : Hypothesis) {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : V → ℕ → Prop) (s : W → ℕ → Prop)
    (hn : 3 ≤ Fintype.card V) (σ : V ≃ W)
    (hσ : ∀ v : V, ∃ φ : G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set W),
      ∀ u x, s (φ u).1 x ↔ r u.1 x)
    (F : Finset ℕ)
    (ih : ∀ x ∈ F, Nonempty (GExt G r (F.erase x) ≃g GExt H s (F.erase x))) :
    Nonempty (GExt G r F ≃g GExt H s F) := by
  unfold Hypothesis at hyp
  refine hyp (V ⊕ {x // x ∈ F}) (W ⊕ {x // x ∈ F}) (GExt G r F) (GExt H s F) ?_ ?_
  · rw [Fintype.card_sum]
    omega
  · unfold Hypomorphic
    refine ⟨Equiv.sumCongr σ (Equiv.refl _), ?_⟩
    rintro (v | x)
    · obtain ⟨φ, hφ⟩ := hσ v
      obtain ⟨a⟩ := ext_del_inl G r F v
      obtain ⟨b⟩ := ext_del_inl H s F (σ v)
      obtain ⟨c⟩ := ext_congr (G.induce ({v}ᶜ : Set V)) (fun u : ↥({v}ᶜ : Set V) => r u.1)
        (H.induce ({σ v}ᶜ : Set W)) (fun u : ↥({σ v}ᶜ : Set W) => s u.1) F φ hφ
      exact ⟨RelIso.trans (RelIso.trans (RelIso.symm a) c) b⟩
    · obtain ⟨a⟩ := ext_del_inr G r F x
      obtain ⟨b⟩ := ext_del_inr H s F x
      obtain ⟨c⟩ := ih x.1 x.2
      exact ⟨RelIso.trans (RelIso.trans (RelIso.symm a) c) b⟩

/-- All gadget graphs over `G` and `H` are isomorphic. -/
theorem ext_iso (hyp : Hypothesis) {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : V → ℕ → Prop) (s : W → ℕ → Prop)
    (hn : 3 ≤ Fintype.card V) (σ : V ≃ W)
    (hσ : ∀ v : V, ∃ φ : G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set W),
      ∀ u x, s (φ u).1 x ↔ r u.1 x)
    (F : Finset ℕ) :
    Nonempty (GExt G r F ≃g GExt H s F) := by
  have aux : ∀ n : ℕ, ∀ F : Finset ℕ, F.card ≤ n →
      Nonempty (GExt G r F ≃g GExt H s F) := by
    intro n
    induction n with
    | zero =>
      intro F hF
      refine ext_step hyp G H r s hn σ hσ F ?_
      intro x hx
      have hpos : 0 < F.card := Finset.card_pos.mpr ⟨x, hx⟩
      exact absurd hpos (by omega)
    | succ n ih =>
      intro F hF
      refine ext_step hyp G H r s hn σ hσ F ?_
      intro x hx
      have hlt := Finset.card_erase_lt_of_mem hx
      exact ih _ (by omega)
  exact aux F.card F le_rfl

/-- Degree, as a natural number. -/
def dg {A : Type} (K : SimpleGraph A) (a : A) : ℕ := Nat.card {b // K.Adj a b}

theorem dg_iso {A B : Type} {K : SimpleGraph A} {L : SimpleGraph B} (φ : K ≃g L) (a : A) :
    dg L (φ a) = dg K a := by
  have E : {b // K.Adj a b} ≃ {b // L.Adj (φ a) b} :=
    φ.toEquiv.subtypeEquiv (fun b => φ.map_adj_iff.symm)
  exact (Nat.card_congr E).symm

def upMap {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ) (v : V) (m : ℕ)
    (hm : ∀ x, r v x → x < m) :
    {b // (GExt G r F).Adj (Sum.inl v) b} → V ⊕ Fin m
  | ⟨Sum.inl u, _⟩ => Sum.inl u
  | ⟨Sum.inr x, h⟩ => Sum.inr ⟨x.1, hm _ ((ext_lr G r F v x).mp h)⟩

theorem upMap_inj {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ) (v : V)
    (m : ℕ) (hm : ∀ x, r v x → x < m) : Function.Injective (upMap G r F v m hm) := by
  rintro ⟨u | x, h⟩ ⟨u' | x', h'⟩ q
  · have q2 : u = u' := Sum.inl.inj q
    subst q2
    rfl
  · first
      | exact absurd q Sum.inl_ne_inr
      | simp [upMap] at q
  · first
      | exact absurd q Sum.inr_ne_inl
      | simp [upMap] at q
  · have q2 : (⟨x.1, hm _ ((ext_lr G r F v x).mp h)⟩ : Fin m)
        = ⟨x'.1, hm _ ((ext_lr G r F v x').mp h')⟩ := Sum.inr.inj q
    have q3 := congrArg Fin.val q2
    have q4 : x = x' := Subtype.ext q3
    subst q4
    rfl

theorem dg_inl_le {V : Type} [Fintype V] (G : SimpleGraph V) (r : V → ℕ → Prop)
    (F : Finset ℕ) (v : V) (m : ℕ) (hm : ∀ x, r v x → x < m) :
    dg (GExt G r F) (Sum.inl v) ≤ Fintype.card V + m := by
  have h := Nat.card_le_card_of_injective (upMap G r F v m hm) (upMap_inj G r F v m hm)
  have h2 : Nat.card (V ⊕ Fin m) = Fintype.card V + m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  exact h.trans h2.le

theorem dg_inl_ge {V : Type} [Fintype V] (G : SimpleGraph V) (r : V → ℕ → Prop)
    (F : Finset ℕ) (v : V) (m : ℕ) (hm : ∀ x, x < m → r v x ∧ x ∈ F) :
    m ≤ dg (GExt G r F) (Sum.inl v) := by
  let f : Fin m → {b // (GExt G r F).Adj (Sum.inl v) b} := fun i =>
    ⟨Sum.inr ⟨i.1, (hm i.1 i.2).2⟩,
      (ext_lr G r F v ⟨i.1, (hm i.1 i.2).2⟩).mpr (hm i.1 i.2).1⟩
  have hf : Function.Injective f := by
    intro i j q
    have q1 := congrArg Subtype.val q
    have q2 : (⟨i.1, (hm i.1 i.2).2⟩ : {x // x ∈ F}) = ⟨j.1, (hm j.1 j.2).2⟩ :=
      Sum.inr.inj q1
    have q3 := congrArg Subtype.val q2
    exact Fin.ext q3
  have h := Nat.card_le_card_of_injective f hf
  have h2 : Nat.card (Fin m) = m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact h2.symm.le.trans h

def rMap {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ)
    (x : {x // x ∈ F}) :
    {b // (GExt G r F).Adj (Sum.inr x) b} → V
  | ⟨Sum.inl u, _⟩ => u
  | ⟨Sum.inr y, h⟩ => ((ext_rr G r F x y).mp h).elim

theorem rMap_inj {V : Type} (G : SimpleGraph V) (r : V → ℕ → Prop) (F : Finset ℕ)
    (x : {x // x ∈ F}) : Function.Injective (rMap G r F x) := by
  rintro ⟨u | y, h⟩ ⟨u' | y', h'⟩ q
  · have q2 : u = u' := q
    subst q2
    rfl
  · exact ((ext_rr G r F x y').mp h').elim
  · exact ((ext_rr G r F x y).mp h).elim
  · exact ((ext_rr G r F x y).mp h).elim

theorem dg_inr_le {V : Type} [Fintype V] (G : SimpleGraph V) (r : V → ℕ → Prop)
    (F : Finset ℕ) (x : {x // x ∈ F}) :
    dg (GExt G r F) (Sum.inr x) ≤ Fintype.card V := by
  have h := Nat.card_le_card_of_injective (rMap G r F x) (rMap_inj G r F x)
  have h2 : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  exact h.trans h2.le

/-- The threshold relation that encodes a colour code `k v` in the degree of `v`. -/
def thr {V : Type} (n : ℕ) (k : V → ℕ) : V → ℕ → Prop :=
  fun v x => x < (n + 1) * (k v + 1)

theorem dg_band {V : Type} [Fintype V] (G : SimpleGraph V) (k : V → ℕ) (n B : ℕ)
    (hB : ∀ v, k v ≤ B) (hn : Fintype.card V = n) (v : V) :
    (n + 1) * (k v + 1)
        ≤ dg (GExt G (thr n k) (Finset.range ((n + 1) * (B + 1)))) (Sum.inl v) ∧
      dg (GExt G (thr n k) (Finset.range ((n + 1) * (B + 1)))) (Sum.inl v)
        ≤ n + (n + 1) * (k v + 1) := by
  subst hn
  constructor
  · refine dg_inl_ge G _ _ v ((Fintype.card V + 1) * (k v + 1)) ?_
    intro x hx
    refine ⟨hx, Finset.mem_range.mpr (lt_of_lt_of_le hx ?_)⟩
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (hB v))
  · refine dg_inl_le G _ _ v ((Fintype.card V + 1) * (k v + 1)) ?_
    intro x hx
    exact hx

theorem band_le {n a b D : ℕ} (h1 : (n + 1) * (a + 1) ≤ D)
    (h2 : D ≤ n + (n + 1) * (b + 1)) : a ≤ b := by
  by_contra h
  have h3 : b + 1 + 1 ≤ a + 1 := by omega
  have h4 : (n + 1) * (b + 1 + 1) ≤ (n + 1) * (a + 1) := Nat.mul_le_mul_left (n + 1) h3
  have h5 : (n + 1) * (b + 1 + 1) = (n + 1) * (b + 1) + (n + 1) := by ring
  rw [h5] at h4
  have h6 := h4.trans (h1.trans h2)
  omega

/-- An isomorphism of large gadget graphs restricts to one that preserves colour codes. -/
theorem descend {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : V → ℕ) (l : W → ℕ) (n B : ℕ) (hBV : ∀ v, k v ≤ B) (hBW : ∀ w, l w ≤ B)
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (Φ : GExt G (thr n k) (Finset.range ((n + 1) * (B + 1))) ≃g
      GExt H (thr n l) (Finset.range ((n + 1) * (B + 1)))) :
    ∃ φ : G ≃g H, ∀ v, l (φ v) = k v := by
  have h1 : ∀ v, ∃ w, Φ (Sum.inl v) = Sum.inl w := by
    intro v
    have hor : (∃ w, Φ (Sum.inl v) = Sum.inl w) ∨ (∃ x, Φ (Sum.inl v) = Sum.inr x) := by
      cases Φ (Sum.inl v) with
      | inl w => exact Or.inl ⟨w, rfl⟩
      | inr x => exact Or.inr ⟨x, rfl⟩
    rcases hor with hw | ⟨x, hx⟩
    · exact hw
    · exfalso
      have a1 := (dg_band G k n B hBV hV v).1
      have a2 := dg_iso Φ (Sum.inl v)
      rw [hx] at a2
      have a3 := dg_inr_le H (thr n l) (Finset.range ((n + 1) * (B + 1))) x
      rw [hW] at a3
      have a4 : n + 1 ≤ (n + 1) * (k v + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have a5 : n + 1 ≤ n := a4.trans (a1.trans (a2.symm.le.trans a3))
      omega
  choose f hf using h1
  have finj : Function.Injective f := by
    intro u v huv
    have t : Φ (Sum.inl u) = Φ (Sum.inl v) := by
      rw [hf u, hf v, huv]
    exact Sum.inl.inj (Φ.toEquiv.injective t)
  have fbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨finj, hV.trans hW.symm⟩
  have hadj : ∀ u v, H.Adj (f u) (f v) ↔ G.Adj u v := by
    intro u v
    have t : (GExt H (thr n l) (Finset.range ((n + 1) * (B + 1)))).Adj
        (Φ (Sum.inl u)) (Φ (Sum.inl v)) ↔
        (GExt G (thr n k) (Finset.range ((n + 1) * (B + 1)))).Adj
        (Sum.inl u) (Sum.inl v) := Φ.map_adj_iff
    rw [hf u, hf v] at t
    exact (ext_ll H _ _ (f u) (f v)).symm.trans (t.trans (ext_ll G _ _ u v))
  have hcol : ∀ v, l (f v) = k v := by
    intro v
    have b1 := dg_band G k n B hBV hV v
    have b2 := dg_band H l n B hBW hW (f v)
    have a := dg_iso Φ (Sum.inl v)
    rw [hf v] at a
    rw [a] at b2
    exact Nat.le_antisymm (band_le b2.1 b1.2) (band_le b1.1 b2.2)
  exact ⟨{ toEquiv := Equiv.ofBijective f fbij
           map_rel_iff' := by
            intro u v
            exact hadj u v }, fun v => hcol v⟩

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro C V W _ _ G c H d hn hdeck
  unfold ColorHypomorphic at hdeck
  obtain ⟨σ, hσ⟩ := hdeck
  obtain ⟨e, he⟩ : ∃ e : C → ℕ, Set.InjOn e (Set.range c ∪ Set.range d) :=
    Set.countable_iff_exists_injOn.mp
      ((Set.finite_range c).union (Set.finite_range d)).countable
  obtain ⟨B, hBV, hBW⟩ : ∃ B : ℕ, (∀ v, e (c v) ≤ B) ∧ (∀ w, e (d w) ≤ B) :=
    ⟨max (Finset.univ.sup (fun v => e (c v))) (Finset.univ.sup (fun w => e (d w))),
      fun v => le_trans (Finset.le_sup (f := fun v => e (c v)) (Finset.mem_univ v))
        (le_max_left _ _),
      fun w => le_trans (Finset.le_sup (f := fun w => e (d w)) (Finset.mem_univ w))
        (le_max_right _ _)⟩
  have hcards : ∀ v : V, ∃ φ : G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set W),
      ∀ u x, thr (Fintype.card V) (fun w => e (d w)) (φ u).1 x ↔
        thr (Fintype.card V) (fun v => e (c v)) u.1 x := by
    intro v
    have hv := hσ v
    unfold ColorIso at hv
    obtain ⟨φ, hφ⟩ := hv
    refine ⟨φ, ?_⟩
    intro u x
    have hu : d (φ u).1 = c u.1 := hφ u
    show x < (Fintype.card V + 1) * (e (d (φ u).1) + 1) ↔
      x < (Fintype.card V + 1) * (e (c u.1) + 1)
    rw [hu]
  obtain ⟨Φ⟩ := ext_iso hyp G H (thr (Fintype.card V) (fun v => e (c v)))
    (thr (Fintype.card V) (fun w => e (d w))) hn σ hcards
    (Finset.range ((Fintype.card V + 1) * (B + 1)))
  obtain ⟨φ, hφ⟩ := descend G H (fun v => e (c v)) (fun w => e (d w)) (Fintype.card V) B
    hBV hBW rfl (Fintype.card_congr σ).symm Φ
  unfold ColorIso
  refine ⟨φ, ?_⟩
  intro v
  have hv : e (d (φ v)) = e (c v) := hφ v
  exact he (Set.mem_union_right _ (Set.mem_range_self _))
    (Set.mem_union_left _ (Set.mem_range_self _)) hv

/-- Using a single colour recovers the reconstruction conjecture. -/
theorem reverse : Result → Hypothesis := by
  intro res
  unfold Result at res
  unfold Hypothesis
  intro V W _ _ G H hn hdeck
  unfold Hypomorphic at hdeck
  obtain ⟨σ, hσ⟩ := hdeck
  have hc : ColorHypomorphic G (fun _ : V => ()) H (fun _ : W => ()) := by
    unfold ColorHypomorphic
    refine ⟨σ, ?_⟩
    intro v
    obtain ⟨ψ⟩ := hσ v
    unfold ColorIso
    exact ⟨ψ, fun _ => rfl⟩
  have hres := res Unit V W G (fun _ => ()) H (fun _ => ()) hn hc
  unfold ColorIso at hres
  obtain ⟨φ, _⟩ := hres
  exact ⟨φ⟩
