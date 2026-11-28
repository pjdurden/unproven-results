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
/-- A graph on at least 3 vertices whose deck equals the deck of its complement admits a
complementing permutation with at most one fixed point and all other cycle lengths
divisible by 4. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → Hypomorphic G Gᶜ →
    ∃ φ : G ≃g Gᶜ,
      (∀ x y : V, (⇑φ) x = x → (⇑φ) y = y → x = y) ∧
      ∀ x : V, Function.minimalPeriod (⇑φ) x = 1 ∨ 4 ∣ Function.minimalPeriod (⇑φ) x

-- @@ Proof
theorem compl_toggle {V : Type} (G : SimpleGraph V) (φ : G ≃g Gᶜ) (a b : V) (hab : a ≠ b) :
    G.Adj (φ a) (φ b) ↔ ¬ G.Adj a b := by
  have h1 : Gᶜ.Adj (φ a) (φ b) ↔ G.Adj a b := φ.map_adj_iff
  rw [SimpleGraph.compl_adj] at h1
  have h2 : φ a ≠ φ b := fun h => hab (φ.injective h)
  tauto

theorem adj_iter {V : Type} (G : SimpleGraph V) (f : V → V) (hinj : Function.Injective f)
    (hf : ∀ a b, a ≠ b → (G.Adj (f a) (f b) ↔ ¬ G.Adj a b)) :
    ∀ n : ℕ, ∀ a b : V, a ≠ b → (G.Adj (f^[n] a) (f^[n] b) ↔ (G.Adj a b ↔ Even n)) := by
  intro n
  induction n with
  | zero => intro a b _; simp
  | succ n ih =>
    intro a b hab
    have hab' : f a ≠ f b := fun h => hab (hinj h)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (f a) (f b) hab',
      hf a b hab, Nat.even_add_one]
    tauto

theorem main : Hypothesis → Result := by
  intro h V _ G hn hyp
  obtain ⟨φ⟩ := h V V G Gᶜ hn hyp
  have hf : ∀ a b, a ≠ b → (G.Adj (φ a) (φ b) ↔ ¬ G.Adj a b) := compl_toggle G φ
  have hit := adj_iter G φ φ.injective hf
  refine ⟨φ, ?_, ?_⟩
  · intro x y hx hy
    by_contra hxy
    have := hf x y hxy
    rw [hx, hy] at this
    tauto
  · intro x
    obtain ⟨k, hk⟩ : ∃ k, Function.minimalPeriod (⇑φ) x = k := ⟨_, rfl⟩
    rw [hk]
    by_cases h0 : k = 0
    · right; simp [h0]
    by_cases h1 : k = 1
    · left; exact h1
    right
    have hper : (⇑φ)^[k] x = x := by
      rw [← hk]; exact Function.iterate_minimalPeriod
    have hfx : φ x ≠ x := by
      intro hfix
      have : Function.minimalPeriod (⇑φ) x = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
      rw [hk] at this
      exact h1 this
    have hev : Even k := by
      have := hit k x (φ x) (Ne.symm hfx)
      have e : (⇑φ)^[k] (φ x) = φ x := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hper]
      rw [e, hper] at this
      tauto
    obtain ⟨m, hm⟩ := hev
    have hm0 : 0 < m := by omega
    have hmk : m < k := by omega
    have hy : (⇑φ)^[m] x ≠ x := by
      have := Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := ⇑φ) (x := x)
        (n := m) (by omega) (by rw [hk]; exact hmk)
      exact this
    have hback : (⇑φ)^[m] ((⇑φ)^[m] x) = x := by
      rw [← Function.iterate_add_apply, ← hm, hper]
    have key := hit m x ((⇑φ)^[m] x) (Ne.symm hy)
    rw [hback] at key
    have hsym : G.Adj ((⇑φ)^[m] x) x ↔ G.Adj x ((⇑φ)^[m] x) := G.adj_comm _ _
    have hev2 : Even m := by tauto
    obtain ⟨r, hr⟩ := hev2
    exact ⟨r, by omega⟩
