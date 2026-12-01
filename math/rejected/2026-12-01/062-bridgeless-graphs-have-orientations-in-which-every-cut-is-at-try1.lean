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
/-- Number of ordered pairs `(v, w)` with `v` in `S`, `w` outside `S`, and the edge
oriented `v → w` by `D`. -/
def outCut {V : Type} [Fintype V] (D : V → V → Bool) (S : V → Bool) : ℕ :=
  (Finset.univ.filter
    (fun p : V × V => S p.1 = true ∧ S p.2 = false ∧ D p.1 p.2 = true)).card

/-- Every finite bridgeless graph has an orientation `D` such that for every vertex
set `S`, edges leaving `S` are at most four times the edges entering `S`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ D : V → V → Bool,
      (∀ v w, D v w = true → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (D v w = true ↔ D w v = false)) ∧
      ∀ S : V → Bool, outCut D S ≤ 4 * outCut D (fun v => !S v)

-- @@ Proof
lemma pt1 (a b : Bool) (x : ℤ) :
    ((if a = true ∧ b = false ∧ decide (0 < x) = true then 1 else 0 : ℕ) : ℤ) ≤
      (if a = true ∧ b = false then (if 0 < x then x else 0) else 0) := by
  by_cases hx : 0 < x
  · cases a <;> cases b <;> simp [hx] <;> omega
  · cases a <;> cases b <;> simp [hx] <;> omega

lemma pt2 (a b : Bool) (x : ℤ) (hx4 : 0 < x → x ≤ 4) :
    (if a = false ∧ b = true then (if 0 < x then x else 0) else 0) ≤
      4 * ((if (!a) = true ∧ (!b) = false ∧ decide (0 < x) = true then 1 else 0 : ℕ) : ℤ) := by
  by_cases hx : 0 < x
  · have h4 := hx4 hx
    cases a <;> cases b <;> simp [hx] <;> omega
  · cases a <;> cases b <;> simp [hx] <;> omega

theorem main : Hypothesis → Result := by
  intro hyp V _ G hG
  obtain ⟨f, hzero, hanti, hbd, hcons⟩ := hyp V G hG
  have hb : ∀ p : V × V, 0 < f p.1 p.2 → f p.1 p.2 ≤ 4 := by
    intro p hp
    have hadj : G.Adj p.1 p.2 := by
      by_contra hn
      have := hzero _ _ hn
      omega
    have h5 := abs_lt.mp (hbd _ _ hadj).2
    omega
  refine ⟨fun v w => decide (0 < f v w), ?_, ?_, ?_⟩
  · intro v w h
    by_contra hn
    have := hzero v w hn
    simp only [decide_eq_true_eq] at h
    omega
  · intro v w hvw
    have h1 := (hbd v w hvw).1
    have h2 := hanti w v
    have h3 : f v w ≠ 0 := abs_pos.mp h1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    constructor <;> intro h <;> omega
  · intro S
    have e1 : ∑ p : V × V, (if S p.1 = true then f p.1 p.2 else 0) = 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro v _
      by_cases h : S v = true <;> simp [h, hcons v]
    have e2 : ∀ p : V × V, (if S p.1 = true then f p.1 p.2 else 0)
        = (if S p.1 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0)
          - (if S p.1 = true then (if 0 < f p.2 p.1 then f p.2 p.1 else 0) else 0) := by
      intro p
      have := hanti p.2 p.1
      split_ifs <;> omega
    have e3 : ∑ p : V × V,
          (if S p.1 = true then (if 0 < f p.2 p.1 then f p.2 p.1 else 0) else 0)
        = ∑ p : V × V,
          (if S p.2 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0) :=
      Fintype.sum_equiv (Equiv.prodComm V V) _ _ (fun p => rfl)
    have e1' : ∑ p : V × V,
          (if S p.1 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0)
        - ∑ p : V × V,
          (if S p.1 = true then (if 0 < f p.2 p.1 then f p.2 p.1 else 0) else 0) = 0 := by
      rw [← Finset.sum_sub_distrib]
      calc _ = ∑ p : V × V, (if S p.1 = true then f p.1 p.2 else 0) :=
            Finset.sum_congr rfl (fun p _ => (e2 p).symm)
        _ = 0 := e1
    rw [e3] at e1'
    have e4 : ∀ p : V × V,
        (if S p.1 = true ∧ S p.2 = false then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0)
        - (if S p.1 = false ∧ S p.2 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0)
        = (if S p.1 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0)
          - (if S p.2 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0) := by
      intro p
      rcases Bool.eq_false_or_eq_true (S p.1) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (S p.2) with h2 | h2 <;> simp [h1, h2]
    have e5 : ∑ p : V × V,
        ((if S p.1 = true ∧ S p.2 = false then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0)
        - (if S p.1 = false ∧ S p.2 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0))
        = ∑ p : V × V,
        ((if S p.1 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0)
          - (if S p.2 = true then (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0)) :=
      Finset.sum_congr rfl (fun p _ => e4 p)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at e5
    have hA : ((outCut (fun v w => decide (0 < f v w)) S : ℕ) : ℤ) ≤
        ∑ p : V × V, (if S p.1 = true ∧ S p.2 = false then
          (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0) := by
      unfold outCut
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_le_sum (fun p _ => pt1 _ _ _)
    have hB : ∑ p : V × V, (if S p.1 = false ∧ S p.2 = true then
          (if 0 < f p.1 p.2 then f p.1 p.2 else 0) else 0) ≤
        4 * ((outCut (fun v w => decide (0 < f v w)) (fun v => !S v) : ℕ) : ℤ) := by
      unfold outCut
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun p _ => pt2 _ _ _ (hb p))
    have hfin : ((outCut (fun v w => decide (0 < f v w)) S : ℕ) : ℤ) ≤
        4 * ((outCut (fun v w => decide (0 < f v w)) (fun v => !S v) : ℕ) : ℤ) := by
      linarith
    exact_mod_cast hfin
