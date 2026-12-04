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
/-- Every finite bridgeless graph has an orientation in which, for every vertex set `S`,
the arcs leaving `S` number at most four times the arcs entering `S`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ O : V → V → Prop,
      (∀ v w, O v w → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (O v w ↔ ¬ O w v)) ∧
      ∀ S : Finset V,
        (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.1 p.2)).card ≤
        4 * (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.2 p.1)).card

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH
  unfold Result
  intro V _ G hG
  classical
  obtain ⟨f, h0, hanti, hbd, hcons⟩ := hH V G hG
  refine ⟨fun v w => 0 < f v w, ?_, ?_, ?_⟩
  · intro v w hvw
    have hp : 0 < f v w := hvw
    by_contra hn
    have := h0 v w hn
    omega
  · intro v w hvw
    show 0 < f v w ↔ ¬ 0 < f w v
    have h1 := hanti v w
    have h2 : f v w ≠ 0 := abs_pos.mp (hbd v w hvw).1
    constructor
    · intro h; omega
    · intro h; omega
  · intro S
    have hB : ∑ v, ∑ w, (if v ∈ S ∧ w ∈ S then f v w else 0) = 0 := by
      have h1 : ∑ v, ∑ w, (if v ∈ S ∧ w ∈ S then f v w else 0)
          = ∑ w, ∑ v, (if v ∈ S ∧ w ∈ S then f v w else 0) := Finset.sum_comm
      have h2 : ∑ w, ∑ v, (if v ∈ S ∧ w ∈ S then f v w else 0)
          = - ∑ w, ∑ v, (if w ∈ S ∧ v ∈ S then f w v else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hv, hw, hanti v w]
      linarith
    have hC : ∑ v, ∑ w, (if v ∈ S then f v w else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : v ∈ S
      · simp [hv, hcons v]
      · simp [hv]
    have hD : ∑ v, ∑ w, (if v ∈ S ∧ w ∉ S then f v w else 0) = 0 := by
      have this : ∀ v w, (if v ∈ S ∧ w ∉ S then f v w else 0)
          = (if v ∈ S then f v w else 0) - (if v ∈ S ∧ w ∈ S then f v w else 0) := by
        intro v w
        by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hv, hw]
      simp only [this, Finset.sum_sub_distrib, hC, hB, sub_zero]
    have hgsum : ∑ p : V × V, (if p.1 ∈ S ∧ p.2 ∉ S then f p.1 p.2 else 0) = 0 := by
      rw [Fintype.sum_prod_type]
      exact hD
    have hpt : ∀ v w, (if v ∈ S ∧ w ∉ S ∧ 0 < f v w then (1:ℤ) else 0) ≤
        (if v ∈ S ∧ w ∉ S then f v w else 0)
          + 4 * (if v ∈ S ∧ w ∉ S ∧ 0 < f w v then (1:ℤ) else 0) := by
      intro v w
      have ha := hanti v w
      have hb1 : 0 < f v w → f v w < 5 := by
        intro hp
        have hadj : G.Adj v w := by
          by_contra hn
          have := h0 v w hn
          omega
        exact (abs_lt.mp (hbd v w hadj).2).2
      have hb2 : 0 < f w v → f w v < 5 := by
        intro hp
        have hadj : G.Adj w v := by
          by_contra hn
          have := h0 w v hn
          omega
        exact (abs_lt.mp (hbd w v hadj).2).2
      by_cases hm : v ∈ S ∧ w ∉ S
      · rw [if_pos hm]
        by_cases hp : 0 < f v w
        · rw [if_pos ⟨hm.1, hm.2, hp⟩, if_neg (fun h => by have := h.2.2; omega)]
          have := hb1 hp
          omega
        · rw [if_neg (fun h => hp h.2.2)]
          by_cases hq : 0 < f w v
          · rw [if_pos ⟨hm.1, hm.2, hq⟩]
            have := hb2 hq
            omega
          · rw [if_neg (fun h => hq h.2.2)]
            omega
      · rw [if_neg hm, if_neg (fun h => hm ⟨h.1, h.2.1⟩),
          if_neg (fun h => hm ⟨h.1, h.2.1⟩)]
        omega
    rw [Finset.card_filter, Finset.card_filter]
    rw [← Nat.cast_le (α := ℤ)]
    push_cast
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (V × V)))
      (fun p (_ : p ∈ (Finset.univ : Finset (V × V))) => hpt p.1 p.2)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hgsum, zero_add] at h1
    convert h1
