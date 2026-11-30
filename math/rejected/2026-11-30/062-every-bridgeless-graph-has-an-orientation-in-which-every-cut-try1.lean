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
/-- Every finite bridgeless graph admits an orientation `D` (each edge gets exactly one
direction) such that for every vertex set `S`, the edges leaving `S` number at most
four times the edges entering `S`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsBridgeless G →
    ∃ D : V → V → Bool,
      (∀ v w, D v w = true → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (D v w = true ↔ D w v = false)) ∧
      ∀ S : Finset V,
        ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2 = true)).card ≤
          4 * ((S ×ˢ Sᶜ).filter (fun p => D p.2 p.1 = true)).card

-- @@ Proof
theorem cut_sum_zero {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ℤ)
    (hanti : ∀ v w, f v w = - f w v) (hcons : ∀ v, ∑ w, f v w = 0) (S : Finset V) :
    ∑ p ∈ S ×ˢ Sᶜ, f p.1 p.2 = 0 := by
  have hA : ∑ v ∈ S, ∑ w ∈ S, f v w = 0 := by
    have h1 : ∑ v ∈ S, ∑ w ∈ S, f v w = ∑ w ∈ S, ∑ v ∈ S, f v w := Finset.sum_comm
    have h2 : ∑ w ∈ S, ∑ v ∈ S, f v w = - ∑ w ∈ S, ∑ v ∈ S, f w v := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun v _ => hanti v w)
    linarith
  have hB : ∑ v ∈ S, ∑ w, f v w = 0 := Finset.sum_eq_zero (fun v _ => hcons v)
  have hsplit : ∑ v ∈ S, ∑ w, f v w
      = ∑ v ∈ S, ∑ w ∈ S, f v w + ∑ v ∈ S, ∑ w ∈ Sᶜ, f v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_add_sum_compl]
  have hprod : ∑ p ∈ S ×ˢ Sᶜ, f p.1 p.2 = ∑ v ∈ S, ∑ w ∈ Sᶜ, f v w := by
    simp only [Finset.sum_product]
  rw [hprod]
  linarith

theorem main : Hypothesis → Result := by
  intro H V _ _ G hG
  obtain ⟨f, hzero, hanti, hbound, hcons⟩ := H V G hG
  have hadj : ∀ v w, f v w ≠ 0 → G.Adj v w := fun v w h => by
    by_contra hc
    exact h (hzero v w hc)
  refine ⟨fun v w => decide (0 < f v w), ?_, ?_, ?_⟩
  · intro v w h
    simp only [decide_eq_true_eq] at h
    exact hadj v w (ne_of_gt h)
  · intro v w h
    have h1 := (hbound v w h).1
    have h2 := hanti w v
    have hne : f v w ≠ 0 := abs_pos.mp h1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    constructor <;> intro hx <;> omega
  · intro S
    have hsum := cut_sum_zero f hanti hcons S
    have hpt : ∀ p ∈ S ×ˢ Sᶜ,
        ((if 0 < f p.1 p.2 then (1:ℤ) else 0) - (if 0 < f p.2 p.1 then (4:ℤ) else 0))
          ≤ f p.1 p.2 := by
      intro p _
      have ha := hanti p.2 p.1
      by_cases hz : f p.1 p.2 = 0
      · split_ifs <;> omega
      · have hb := (hbound p.1 p.2 (hadj _ _ hz)).2
        obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
        split_ifs <;> omega
    have hle : ∑ p ∈ S ×ˢ Sᶜ,
        ((if 0 < f p.1 p.2 then (1:ℤ) else 0) - (if 0 < f p.2 p.1 then (4:ℤ) else 0)) ≤ 0 :=
      (Finset.sum_le_sum hpt).trans hsum.le
    rw [Finset.sum_sub_distrib] at hle
    have hP : (((S ×ˢ Sᶜ).filter (fun p => decide (0 < f p.1 p.2) = true)).card : ℤ)
        = ∑ p ∈ S ×ˢ Sᶜ, (if 0 < f p.1 p.2 then (1:ℤ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases h : 0 < f p.1 p.2 <;> simp [h]
    have hN : ∑ p ∈ S ×ˢ Sᶜ, (if 0 < f p.2 p.1 then (4:ℤ) else 0)
        = 4 * (((S ×ˢ Sᶜ).filter (fun p => decide (0 < f p.2 p.1) = true)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases h : 0 < f p.2 p.1 <;> simp [h]
    have key : (((S ×ˢ Sᶜ).filter (fun p => decide (0 < f p.1 p.2) = true)).card : ℤ)
        ≤ 4 * (((S ×ˢ Sᶜ).filter (fun p => decide (0 < f p.2 p.1) = true)).card : ℤ) := by
      rw [hP, ← hN]
      linarith
    exact_mod_cast key
