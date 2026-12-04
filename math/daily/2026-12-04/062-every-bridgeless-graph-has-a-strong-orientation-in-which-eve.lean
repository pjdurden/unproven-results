-- @@ Hyp
/-- A simple graph is bridgeless if no edge is a bridge: deleting any edge leaves
its two endpoints still connected. -/
def IsBridgeless {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v

/-- A nowhere-zero `k`-flow on a finite graph `G`. It is an integer-valued function `f`
on ordered vertex pairs with these properties:
* `f` vanishes off the edges.
* `f` is antisymmetric, so `f v w` is the flow along the edge in the direction `v → w`.
  This is the same as fixing an orientation and allowing integer values.
* Every edge carries a nonzero value with absolute value less than `k`.
* Flow is conserved at every vertex: the net outflow is zero. -/
def HasNowhereZeroFlow {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → V → ℤ,
    (∀ v w, ¬ G.Adj v w → f v w = 0) ∧
    (∀ v w, f v w = - f w v) ∧
    (∀ v w, G.Adj v w → 0 < |f v w| ∧ |f v w| < (k : ℤ)) ∧
    (∀ v, ∑ w, f v w = 0)

/-- Tutte's 5-flow conjecture: every finite bridgeless graph has a nowhere-zero 5-flow.
Stating it for simple graphs is equivalent to the multigraph version. Subdividing
parallel edges and loops keeps a graph bridgeless, and it gives a one-to-one
correspondence between nowhere-zero flows. -/
def Hypothesis : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsBridgeless G → HasNowhereZeroFlow G 5

-- @@ Stmt
open Classical in
/-- Every finite bridgeless graph has an orientation in which every nonempty edge cut is
crossed in both directions, and every edge cut with at least six edges is crossed at least
twice in each direction. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ O : V → V → Prop,
      (∀ v w, O v w → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (O v w ↔ ¬ O w v)) ∧
      ∀ S : Finset V,
        (1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card →
          1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.1 p.2)).card ∧
          1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.2 p.1)).card) ∧
        (6 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card →
          2 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.1 p.2)).card ∧
          2 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.2 p.1)).card)

-- @@ Proof
theorem cross_sum_zero {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ℤ)
    (hanti : ∀ v w, f v w = - f w v) (hcons : ∀ v, ∑ w, f v w = 0) (S : Finset V) :
    ∑ v ∈ S, ∑ w ∈ Sᶜ, f v w = 0 := by
  have hin : ∑ v ∈ S, ∑ w ∈ S, f v w = 0 := by
    have h1 : ∑ v ∈ S, ∑ w ∈ S, f v w = ∑ w ∈ S, ∑ v ∈ S, f v w := Finset.sum_comm
    have h2 : ∑ w ∈ S, ∑ v ∈ S, f v w = - ∑ w ∈ S, ∑ v ∈ S, f w v := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _
      exact hanti v w
    linarith
  have htot : ∑ v ∈ S, ∑ w, f v w = 0 := Finset.sum_eq_zero (fun v _ => hcons v)
  have hsplit : ∑ v ∈ S, ∑ w, f v w
      = ∑ v ∈ S, ∑ w ∈ S, f v w + ∑ v ∈ S, ∑ w ∈ Sᶜ, f v w := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_add_sum_compl]
  linarith

theorem pair_sum_zero {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ℤ)
    (hanti : ∀ v w, f v w = - f w v) (hcons : ∀ v, ∑ w, f v w = 0) (S : Finset V) :
    ∑ p ∈ S ×ˢ Sᶜ, f p.1 p.2 = 0 := by
  rw [Finset.sum_product]
  exact cross_sum_zero f hanti hcons S

theorem count_bound {α : Type} (T : Finset α) (g : α → ℤ) (hsum : ∑ p ∈ T, g p = 0)
    (hb : ∀ p, -4 ≤ g p ∧ g p ≤ 4) :
    ∑ p ∈ T, (if 0 < g p then (1:ℤ) else 0) ≤ 4 * ∑ p ∈ T, (if g p < 0 then (1:ℤ) else 0) := by
  have hpos : ∑ p ∈ T, (if 0 < g p then (1:ℤ) else 0)
      ≤ ∑ p ∈ T, (if 0 < g p then g p else 0) := by
    apply Finset.sum_le_sum
    intro p _
    split_ifs <;> omega
  have hneg : ∑ p ∈ T, (if g p < 0 then -g p else 0)
      ≤ 4 * ∑ p ∈ T, (if g p < 0 then (1:ℤ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have := hb p
    split_ifs <;> omega
  have hdiff : ∑ p ∈ T, (if 0 < g p then g p else 0)
      = ∑ p ∈ T, (if g p < 0 then -g p else 0) := by
    have h : ∑ p ∈ T, ((if 0 < g p then g p else 0) - (if g p < 0 then -g p else 0)) = 0 := by
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> omega
    rw [Finset.sum_sub_distrib] at h
    linarith
  linarith

theorem core {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → V → ℤ)
    (h0 : ∀ v w, ¬ G.Adj v w → f v w = 0)
    (hanti : ∀ v w, f v w = - f w v)
    (hne : ∀ v w, G.Adj v w → f v w ≠ 0)
    (hb4 : ∀ v w, -4 ≤ f v w ∧ f v w ≤ 4)
    (hcons : ∀ v, ∑ w, f v w = 0) (S : Finset V)
    (A B C : Finset (V × V))
    (hA : ∀ p, p ∈ A ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)
    (hB : ∀ p, p ∈ B ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ 0 < f p.1 p.2)
    (hC : ∀ p, p ∈ C ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ 0 < f p.2 p.1) :
    (1 ≤ A.card → 1 ≤ B.card ∧ 1 ≤ C.card) ∧
    (6 ≤ A.card → 2 ≤ B.card ∧ 2 ≤ C.card) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (V × V),
      T = Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S) := ⟨_, rfl⟩
  have hTeq : T = S ×ˢ Sᶜ := by
    rw [hT]; ext p; simp
  have hsum : ∑ p ∈ T, f p.1 p.2 = 0 := by
    rw [hTeq]; exact pair_sum_zero f hanti hcons S
  have hsum2 : ∑ p ∈ T, -f p.1 p.2 = 0 := by
    rw [Finset.sum_neg_distrib, hsum, neg_zero]
  have hb5 : ∀ p : V × V, -4 ≤ -f p.1 p.2 ∧ -f p.1 p.2 ≤ 4 := by
    intro p
    have := hb4 p.1 p.2
    constructor <;> omega
  have cb1 : ∑ p ∈ T, (if 0 < f p.1 p.2 then (1:ℤ) else 0)
      ≤ 4 * ∑ p ∈ T, (if f p.1 p.2 < 0 then (1:ℤ) else 0) :=
    count_bound T (fun p => f p.1 p.2) hsum (fun p => hb4 p.1 p.2)
  have cb2 : ∑ p ∈ T, (if 0 < -f p.1 p.2 then (1:ℤ) else 0)
      ≤ 4 * ∑ p ∈ T, (if -f p.1 p.2 < 0 then (1:ℤ) else 0) :=
    count_bound T (fun p => -f p.1 p.2) hsum2 hb5
  have e3 : ∑ p ∈ T, (if 0 < -f p.1 p.2 then (1:ℤ) else 0)
      = ∑ p ∈ T, (if f p.1 p.2 < 0 then (1:ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> omega
  have e4 : ∑ p ∈ T, (if -f p.1 p.2 < 0 then (1:ℤ) else 0)
      = ∑ p ∈ T, (if 0 < f p.1 p.2 then (1:ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> omega
  have hsplit : ∑ p ∈ T, (if f p.1 p.2 ≠ 0 then (1:ℤ) else 0)
      = ∑ p ∈ T, (if 0 < f p.1 p.2 then (1:ℤ) else 0)
        + ∑ p ∈ T, (if f p.1 p.2 < 0 then (1:ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> omega
  have eA : A = T.filter (fun p => f p.1 p.2 ≠ 0) := by
    ext p
    rw [hA, hT]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, hne _ _ h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_contra hn
      exact h3 (h0 _ _ hn)
  have eB : B = T.filter (fun p => 0 < f p.1 p.2) := by
    ext p
    rw [hB, hT]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
  have eC : C = T.filter (fun p => f p.1 p.2 < 0) := by
    ext p
    rw [hC, hT]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hanti p.1 p.2
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, by omega⟩
  have hcA : (A.card : ℤ) = ∑ p ∈ T, (if f p.1 p.2 ≠ 0 then (1:ℤ) else 0) := by
    rw [eA]
    first
      | rw [Finset.sum_boole]
      | simp [Finset.sum_boole]
      | rw [Finset.natCast_card_filter]
  have hcB : (B.card : ℤ) = ∑ p ∈ T, (if 0 < f p.1 p.2 then (1:ℤ) else 0) := by
    rw [eB]
    first
      | rw [Finset.sum_boole]
      | simp [Finset.sum_boole]
      | rw [Finset.natCast_card_filter]
  have hcC : (C.card : ℤ) = ∑ p ∈ T, (if f p.1 p.2 < 0 then (1:ℤ) else 0) := by
    rw [eC]
    first
      | rw [Finset.sum_boole]
      | simp [Finset.sum_boole]
      | rw [Finset.natCast_card_filter]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem main : Hypothesis → Result := by
  intro hyp V _ G hG
  obtain ⟨f, h0, hanti, hb, hcons⟩ := hyp V G hG
  have hb4 : ∀ v w, -4 ≤ f v w ∧ f v w ≤ 4 := by
    intro v w
    by_cases h : G.Adj v w
    · have h3 : |f v w| < 5 := by exact_mod_cast (hb v w h).2
      rw [abs_lt] at h3
      constructor <;> omega
    · rw [h0 v w h]; norm_num
  have hne : ∀ v w, G.Adj v w → f v w ≠ 0 := by
    intro v w h hz
    have := (hb v w h).1
    rw [hz, abs_zero] at this
    exact lt_irrefl 0 this
  refine ⟨fun v w => 0 < f v w, ?_, ?_, ?_⟩
  · intro v w h
    have h' : 0 < f v w := h
    by_contra hn
    have := h0 v w hn
    omega
  · intro v w h
    show 0 < f v w ↔ ¬ 0 < f w v
    have h1 := hne v w h
    have h2 := hanti v w
    constructor
    · intro h3 h4
      omega
    · intro h3
      omega
  · intro S
    exact core G f h0 hanti hne hb4 hcons S _ _ _
      (fun p => by simp) (fun p => by simp) (fun p => by simp)
